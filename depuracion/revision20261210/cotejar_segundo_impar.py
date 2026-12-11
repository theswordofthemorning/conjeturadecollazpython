"""Comprueba rampas con un segundo impar añadido entre dos bloques de mitades."""
import argparse
from fractions import Fraction
from cotejar_prefijos_del_maximo import candidatos_filtrados, reconocedor, resolver
from cotejar_rampas_cuarto_absoluto import cruza_antes, masa, programa_en_racional, tiene_aditivo


def parametros(t, impares, j):
    prefijo = [p for p in impares if t+p<j]
    k = len(prefijo)
    c = sum(3**(k-i-1)<<p for i,p in enumerate(prefijo))-3**k
    return t+k,c


def comprobar(t, impares, j, banda, digitos, refinar):
    if not impares or impares[0]!=1 or impares!=sorted(set(impares)):
        raise ValueError('Las posiciones impares deben ser crecientes y comenzar en 1.')
    st = t+len(impares)
    d = (3**st).bit_length()
    _,c_final = parametros(t,impares,d)
    u0 = Fraction(-c_final,3**st)
    m0 = (1<<t)*u0-1
    rutas = [programa_en_racional(m0-i,d) for i in range(5)]
    cita = next(h for h in range(d) if rutas[4][h]==rutas[0][h])
    assert not any(rutas[k][h]==rutas[0][h] for k in (1,2,3) for h in range(d))
    assert all((3**rutas[0][h][1] >= 1<<h) == (h<d) for h in range(d+1))
    assert t+impares[-1]+1<=d and cita<=j+1 and j<d

    s,c = parametros(t,impares,j)
    a = j-t
    pot = [3**r for r in range(s+1)]
    p = Fraction(pot[s],1<<j)
    residuo = (c*pow(2,-a,pot[s]))%pot[s]
    maximo,testigos = resolver(residuo,s,Fraction(1))
    assert maximo==p
    esperados = [-5,-1] if j>=cita else [-1]
    assert all(h==j and r==s for h,r,b in testigos), testigos
    assert sorted(Fraction((c<<(j-a))-b,pot[s]) for h,r,b in testigos)==esperados
    assert p>1
    # Un máximo superior habría figurado en la primera pasada. Como el candidato
    # alcanza P, cada grado está acotado por P y se puede afinar por separado.
    ancho = Fraction(s,3)
    if refinar:
        por_grado = [p/8]*(s+1)
        for h,r,b in candidatos_filtrados(residuo,pot,p/8,Fraction(1,8),techo=p):
            por_grado[r] = max(por_grado[r],Fraction(pot[r],1<<h))
        ancho = sum(por_grado[1:])/(3*p)
    verificar = reconocedor(pot)
    modulo = 3**digitos
    sumas = [Fraction(0) for _ in range(modulo)]
    precoces = set()
    firmas = []
    for l in range(banda):
        h = j+l
        centro = Fraction(c<<(h-a),pot[s])
        inferior,superior = centro-ancho*(1<<l),centro
        z = -((-inferior.numerator)//inferior.denominator)
        cuenta = 0
        for z in range(z+(z%2==0),superior.numerator//superior.denominator+1,2):
            b = (c<<(h-a))-pot[s]*z
            if not verificar(b,s,h):
                continue
            assert b%2 and tiene_aditivo(b,s,h,pot)
            cuenta += 1
            for u in range(modulo):
                x = (z+(u<<(h-a)))%modulo
                if cruza_antes(x,digitos,2**l):
                    precoces.add(u)
                sumas[u] += masa(x,digitos)/4**l
        firmas.append(cuenta)
    assert Fraction(3,2)**(digitos-1)<=2**banda
    mayor = max(masa(x,digitos) for x in range(modulo))
    cola = mayor*(ancho/2**banda+Fraction(4,3*4**banda))
    u = min(set(range(modulo))-precoces,key=sumas.__getitem__)
    bien = 1-sumas[u]-cola
    assert bien>0
    print(f't={t}, posiciones={impares}, J={cita}, D={d}, auditado j={j}, sector '
          f'{3**(t-2)*u0.numerator*pow(u0.denominator,-1,8)%8}, u≡{u} (mod {modulo}).')
    print(f'Máximo {p}, empates {esperados}. Prefijos de grado {s}: {firmas}.')
    print(f'Masa de la frontera {sumas[u]}, cola ≤{cola}.')
    print(f'Fracción relativa garantizada ≥{bien}, al menos {int(bien*10**6)} por millón.')
    if j<cita:
        r,c = parametros(t,impares,cita)
        pot = [3**i for i in range(r+1)]
        x = (c*pow(2,t-cita,pot[r]))%pot[r]
        p = Fraction(pot[r],1<<cita)
        w = next(((h,k,b) for h,k,b in candidatos_filtrados(x,pot,p,Fraction(1))
                  if pot[k]<<cita > pot[r]<<h),None)
        if w:
            h,k,b = w
            print(f'Otro visitante obligado en J por (reloj, peso, aditivo)={w}.')


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    grupo = ap.add_mutually_exclusive_group(required=True)
    grupo.add_argument('--casos',nargs='+',help='Longitud:pares intermedios:sitio auditado.')
    grupo.add_argument('--palabras',nargs='+',help='Longitud:posiciones impares separadas por coma:sitio auditado.')
    ap.add_argument('--cota-simple',action='store_true',help='Usar el máximo global en todos los grados.')
    ap.add_argument('--banda',type=int,required=True)
    ap.add_argument('--digitos',type=int,required=True)
    args = ap.parse_args()
    if min(args.banda,args.digitos)<1:
        ap.error('Banda y dígitos deben ser positivos.')
    for caso in args.casos or []:
        t,e,j = map(int,caso.split(':'))
        comprobar(t,[1,e+2],j,args.banda,args.digitos,not args.cota_simple)
    for palabra in args.palabras or []:
        t,indices,j = palabra.split(':')
        comprobar(int(t),list(map(int,indices.split(','))),int(j),args.banda,args.digitos,not args.cota_simple)
