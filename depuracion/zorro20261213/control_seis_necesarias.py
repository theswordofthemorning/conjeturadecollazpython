"""La familia 3+72t, revisada por ascenso físico y por último impar."""
from verificar_bloques import avanza, clasificar


def control():
    restantes = []
    for t in range(32):
        n = 3+72*t
        assert avanza(n,3)==(4+81*t,2)
        for j in range(1,9):
            y,w = avanza(n,j)
            if y<n and 3**w<2**j:
                break
        else:
            x,p = avanza(n,8)
            assert clasificar(n,8,x,p+2)==0
            restantes.append(t)
    assert restantes==[7,11,19,27]
    print('Índices sin bajada y sin F en 8',restantes)
    for t in (0,1,3,71):
        n = 1947+(9<<9)*t
        m = 1095+(32*3**4)*t
        y,w = avanza(n,9)
        assert 0<m<n and avanza(m,5)==(y,4) and w==6
        assert y==2774+3**8*t and all(3**avanza(n,j)[1]>2**j for j in range(1,10))
    print('Comprobado el enlace en 9 y las pendientes de 1947 y 1095')


if __name__=='__main__':
    control()
