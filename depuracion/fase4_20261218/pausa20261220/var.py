import subprocess,sys,time
from fractions import Fraction as F
def arr(x,y):return -(-x//y)
S=2**44
def psi(a,b):
    q=2**56
    v=arr(q*b,2*(a+b))
    t=0
    for j in range(1,34):
        t+=v
        v=arr(v*b*j,2*(a+b*(j+1)))
    t+=2*v
    return arr(t*S,q)
def run(d,h,r,t,j,p,c,e,b,beta,top,alfa):
    m=3**d
    a=2**h-2**12-1
    cargos=[psi(1024*a,2*m*2**k) for k in range(j+10)]
    inicio=time.monotonic()
    out=subprocess.check_output(['./var',str(d),str(r),str(t),str(j),str(p),str(c),str(e),str(b)],input=' '.join(map(str,[beta,top,alfa]+cargos)).encode())
    M,w,carga,total=map(int,out.decode().split())
    assert w<=2**43
    q=F(total,3*M*S*2**50)
    print(d,h,r,t,j,p,c,beta,top,alfa,float(q),M,w,carga,total,round(time.monotonic()-inicio,1),flush=True)
for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
    run(d,*map(int,sys.argv[3:]))
