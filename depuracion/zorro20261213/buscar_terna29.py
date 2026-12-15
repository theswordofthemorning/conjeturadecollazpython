"""Búsqueda por paridades comunes. Se conserva un representante por estado."""
from argparse import ArgumentParser


def buscar(izquierda, derecha, plazo):
    assert 0 < izquierda < derecha and plazo>=2
    potencias = [3**i for i in range(derecha+plazo+1)]

    def paso(b, a, bit):
        # Sitio aumentado en uno. Una entrada impar multiplica por 3/2.
        x = b+potencias[a]*bit
        if x%2:
            return (x+1)//2,a
        return 3*x//2,a+1

    # U impar. En orden de centro, izquierda y derecha, las cantidades
    # aumentadas empiezan en 3^derecha U, 3^(derecha-izquierda) U y U.
    e,a = derecha,derecha-izquierda
    actuales = [(e,a,0,(potencias[e]+1)//2,(potencias[a]+1)//2,1,1)]
    for h in range(2,plazo+1):
        siguientes = {}
        for e,a,b,z,x,y,r in actuales:
            for bit in (0,1):
                centro,u = paso(z,e,bit)
                bajo,v = paso(x,a,bit)
                alto,w = paso(y,b,bit)
                if max(abs(v+1-u),abs(w-u-1))>plazo-h:
                    continue
                if len({(u,centro),(v,bajo),(w,alto)})<3:
                    continue
                nuevo = r+(bit<<(h-1))
                if u==v+1 and w==u+1 and centro==3*bajo and alto==3*centro:
                    return h,nuevo,(potencias[derecha]*nuevo)%(1<<h),u,v,w,centro,bajo,alto
                # Se descartan sólo duplicados de las relaciones entre los
                # tres sitios. El representante conserva todos sus dígitos.
                m = min(u,v,w)
                base = centro if u==m else bajo if v==m else alto
                clave = (u-m,v-m,w-m,centro-base*potencias[u-m],
                         bajo-base*potencias[v-m],alto-base*potencias[w-m])
                siguientes.setdefault(clave,(u,v,w,centro,bajo,alto,nuevo))
        actuales = siguientes.values()
    return None


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--izquierda',type=int,required=True)
    parser.add_argument('--derecha',type=int,required=True)
    parser.add_argument('--plazo',type=int,required=True)
    args = parser.parse_args()
    print(buscar(args.izquierda,args.derecha,args.plazo))
