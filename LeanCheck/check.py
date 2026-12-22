"""Run with python check.py [path-to-lean]. No network or third-party packages."""
from pathlib import Path
import hashlib, re, subprocess, sys, tempfile
root = Path(__file__).resolve().parent
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
def run(*args):
    return subprocess.run([lean,*args], cwd=root, encoding="utf-8", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
version = run("--version")
print(version.stdout.strip())
require(version.returncode == 0 and "version 4.29.0," in version.stdout, "Use Lean 4.29.0")
path = root / "Crossing.lean"
src = path.read_text(encoding="utf-8")
print("SHA256", hashlib.sha256(path.read_bytes()).hexdigest())
require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",src), "Review source")
names = re.findall(r"^theorem (\w+)",src,re.M)
result = run("Crossing.lean")
print(result.stdout.strip())
require(result.returncode == 0 and "warning:" not in result.stdout, "Lean check failed")
lines = result.stdout.strip().splitlines()
require(len(names)==len(lines)==22, "Unexpected theorem count")
for name,line in zip(names,lines):
    prefix = "'Crossing."+name+"' "
    require(line.startswith(prefix), "Missing report for "+name)
    report = line[len(prefix):]
    if report == "does not depend on any axioms":
        continue
    m = re.fullmatch(r"depends on axioms: \[(.*)\]",report)
    require(m and set(m[1].split(", ")) <= {"propext","Quot.sound","Classical.choice"},
            "Unexpected dependencies for "+name)
print("PASS: 22 declarations and dependency reports")
# Deliberately false statements. The changed files are temporary.
with tempfile.TemporaryDirectory() as work:
    for name,old,new in [("slotCount","8*H^3*D","7*H^3*D"),
                         ("near","101*s","99*s"),
                         ("margins","1633*6931","1600*6931")]:
        i=src.index(old,src.index("theorem "+name))
        f=Path(work)/"Negative.lean"
        f.write_text(src[:i]+new+src[i+len(old):],encoding="utf-8")
        neg=run(str(f))
        number=src[:i].count("\n")+1
        require(neg.returncode != 0 and any("Negative.lean:"+str(j)+":" in neg.stdout
                for j in range(number,number+22)) and "error" in neg.stdout, neg.stdout)
        print("Negative control rejected:",name,old,"->",new)
