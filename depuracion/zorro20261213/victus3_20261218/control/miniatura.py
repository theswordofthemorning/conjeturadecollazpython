"""Búsqueda hacia delante. Dos paridades libres para todo resto de módulo impar."""
import csv,subprocess,sys
def libres(e,k,h):
    m=3**(e+k)
    p=3**e
    desde=574085%p
    visit=bytearray([255])*m
    q=list(range(desde,m,p))
    for y in q:
        visit[y]=0
    for _ in range(h):
        qq=[]
        for y,odd in [(v,visit[v]) for v in q]:
            v=(y+(y&1)*m)//2
            if odd<visit[v]:
                visit[v]=odd
                qq.append(v)
            w=3*y+1
            w=((w+(w&1)*m)//2)%m
            if odd<k and odd+1<visit[w]:
                visit[w]=odd+1
                qq.append(w)
        q=qq
    miss=[y for y in range(m) if y%3 and visit[y]==255]
    return 2*m//3,len(miss),max(miss,default=0),sum(miss)%(2**64)

def prueba(path):
    for e,c,name,h,k in [(5,2,"pequeno",h,7) for h in (0,8,14,18,21,23,27,31,42)]+[(8,4,"medio",34,6)]:
        raw=subprocess.check_output([path,name,str(h),str(k),"2"],stderr=subprocess.DEVNULL,text=True)
        rows={int(x[1]):tuple(map(int,x[2:])) for x in csv.reader(raw.splitlines()) if x[0]=="falta"}
        for j in range(c,k+1):
            ref=libres(e,j,h)
            assert ref==rows[j],(e,h,j,ref,rows[j])
        print(name,h,k,"último",rows[k],"OK",flush=True)
if __name__=="__main__":
    prueba(sys.argv[1])
