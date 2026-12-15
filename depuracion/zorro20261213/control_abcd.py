"""Comprobaciones independientes de la partición y las cuatro casillas en SQLite."""
from abcd import BANDAS, PONDERADAS, tabla_ponderada


def leer_mascaras(db, fecha, h, plazo):
    primero = (1 << h)+(8-(1 << h)) % 12
    lista = []
    for x, n, codigos in db.execute("""SELECT primero,total,codigos FROM fase3bandas
            WHERE fecha=? AND indice=? AND plazo=? ORDER BY primero""", (fecha, h, plazo)):
        assert x == primero and len(codigos) == n
        lista.append(codigos)
        primero += 12*n
    assert primero-12 < 2 << h <= primero
    return ''.join(lista).encode('ascii')


def verificar_banda(db, v):
    h, fecha, plazo = v['indice'], v['fecha'], v['plazo']
    actual = leer_mascaras(db, fecha, h, plazo)
    origen = leer_mascaras(db, fecha, h, h) if v['serie'] == 'abc_herencia' else actual
    m, n = BANDAS[v['serie']]
    f = actual.translate(bytes(int(bool((i-65) & m)) for i in range(256)))
    c = origen.translate(bytes(int(bool((i-65) & n)) for i in range(256)))
    u = (int.from_bytes(f, 'big') | int.from_bytes(c, 'big')).to_bytes(len(f), 'big')
    assert len(f) == v['total'] and v['bits'] == h+1
    assert f.count(1) == v['formula'] and c.count(1) == v['copa']
    assert u.count(0) == v['huecos'] and u.count(1)-f.count(1) == v['ganancia']
    assert f.count(1)+c.count(1)-u.count(1) == v['ambas']
    for campo, datos in zip(('bits_formula', 'bits_copa', 'bits_union'), (f, c, u)):
        d = v[campo]
        if d == 0:
            assert datos.count(datos[0]) == len(datos)
        else:
            assert d >= 3
            salto = 1 << (d-2)
            assert datos[:-salto] == datos[salto:]
            salto //= 2
            assert datos[:-salto] != datos[salto:]


def verificar_cruces(db):
    filas = db.execute('SELECT * FROM fase3abcd').fetchall()
    cuenta, grupos = db.execute("""SELECT count(*), count(DISTINCT serie||'/'||fecha||'/'||indice)
        FROM fase3variaciones WHERE serie GLOB 'abc_*'""").fetchone()
    assert len(filas) == cuenta-grupos
    for fila in filas:
        pares = db.execute("""SELECT antes,despues,cantidad FROM fase3movimientos
            WHERE serie=? AND fecha=? AND indice=? AND inicial=? AND plazo=?""",
            tuple(fila)[:5]).fetchall()
        assert sum(n for _, _, n in pares) == fila['total']
        for i, (campo, ampliada, quedan) in enumerate(
                [('A', 'C', 'quedan_inicial'), ('B', 'D', 'quedan_final')]):
            assert sum(p[2] for p in pares if p[i] % 2) == fila[campo]
            assert sum(p[2] for p in pares if p[i]) == fila[ampliada]
            assert sum(p[2] for p in pares if not p[i]) == fila[quedan]
        assert fila['cambio'] == sum(n*((b == 2)-(a == 2)) for a,b,n in pares)
        if fila['serie'].startswith('abc_tritonas'):
            assert all(a & b == a for a,b,n in pares)
    def recuento(serie, indice, plazo):
        return tuple(db.execute("""SELECT A,B,C,D,quedan_final,cambio FROM fase3abcd
            WHERE serie=? AND indice=? AND plazo=? AND fecha='2026-12-14'""",
            ('abc_'+serie, indice, plazo)).fetchone())
    assert recuento('tritonas', 26, 30) == (4401999, 4678629, 4428412, 4699626, 892779, -5416)
    assert recuento('herencia', 26, 30)[-1] == 25
    assert recuento('tritonas_muestra', 44, 48)[4] == 116
    assert recuento('afines', 107, 28) == (0, 5844, 75, 5919, 158, 0)
    assert recuento('visitas', 2, 1) == (0, 21, 2, 21, 0, -2)
    assert recuento('borde', 44, 48)[-1] == 179
    assert recuento('borde', 44, 45)[-1] == 2
    assert recuento('borde_tritonas', 44, 48)[4] == 110
    for h in range(9, 45):
        candidatos = {(2**(h+2)-2**r)//3 for r in range(2, h)
                      if (2**(h+2)-2**r) % 9 == 6}
        antes = db.execute("""SELECT resto FROM fase3clases WHERE serie='abc_borde'
            AND indice=? AND plazo=? AND formula=0 AND copa=1""", (h,h+1))
        assert {int(x) for x, in antes} <= candidatos
    print('OK: pares A/B/C/D y sus movimientos', len(filas))

def verificar_prefijo(db, v, precision):
    f, c = PONDERADAS[v['serie']]
    tabla = tabla_ponderada(v['serie'])
    sql = f"""SELECT resto,{f}<=?,{c}<=?,cantidad FROM {tabla}
        WHERE fecha=? AND indice=?"""
    datos = db.execute(sql,(v['plazo'],v['plazo'],v['fecha'],v['indice'])).fetchall()
    assert v['total'] == sum(n for _,x,y,n in datos)
    assert v['formula'] == sum(n for _,x,y,n in datos if x)
    assert v['copa'] == sum(n for _,x,y,n in datos if y)
    assert v['ambas'] == sum(n for _,x,y,n in datos if x and y)
    for campo, reglas in (('bits_formula', (1,)), ('bits_copa', (2,)), ('bits_union', (1,2))):
        assert v[campo] == precision(datos,v['bits'],reglas)


def verificar_transferencia(db):
    assert db.execute("""SELECT count(*) FROM fase3prefijos
        WHERE uno!=cuatro OR min(cuatro,forma)!=cinco OR cinco!=doce""").fetchone()[0] == 0
    for h, n in [(80,6),(88,46),(107,6077),(126,481280)]:
        assert db.execute('SELECT sum(cantidad) FROM fase3prefijos WHERE indice=?',
                          (h,)).fetchone()[0] == n
    sql = """SELECT plazo,formula,copa,huecos FROM fase3variaciones
        WHERE serie='abc_cinco' AND indice=126 AND plazo IN (26,66) ORDER BY plazo"""
    assert [tuple(r) for r in db.execute(sql)] == [
        (26,0,6383,474897), (66,481229,481256,24)]
    for h,avisos,fin in [(107,75,0),(126,6383,19)]:
        alertas = dict(db.execute("""SELECT plazo,ganancia FROM fase3variaciones
            WHERE serie='abc_quinto_cifras' AND indice=?""",(h,)))
        assert [alertas[k] for k in (22,23,26,66)] == [0,avisos,avisos,fin]
        assert db.execute("""SELECT sum(cantidad) FROM fase3prefijos
            WHERE indice=? AND aviso=23 AND cinco>26""",(h,)).fetchone()[0]==avisos
    seleccion = {int(x) for x, in db.execute("""SELECT resto FROM fase3prefijos
        WHERE indice=126 AND cuatro=67""")}
    assert len(seleccion) == 51
    for serie,primera,ampliada in [('abc_tardias',103,85), ('abc_tardias_tres',103,85),
                                    ('abc_tardias_cinco',85,85)]:
        for plazo,f,c in db.execute('SELECT plazo,formula,copa FROM fase3variaciones WHERE serie=?',
                                    (serie,)):
            residuos = db.execute('SELECT resto FROM fase3clases WHERE serie=? AND plazo=?',
                                  (serie,plazo))
            assert {int(x) % (1 << 66) for x, in residuos} == seleccion
            assert f == (51 if plazo >= primera else 0)
            assert c == (51 if plazo >= ampliada else 27 if serie == 'abc_tardias_cinco' else 0)
    print('OK: cuatro presupuestos de visita y formas hasta el corte 66.')

    esperadas = [(80,6,1,28,28,0), (88,46,1,28,28,0), (107,6077,21,66,66,0),
                 (126,481280,84,103,85,0), (145,38066522,2099,141,93,204),
                 (164,3002966497,37052,160,112,6018)]
    sql = """SELECT indice,sum(cantidad),count(*),max(uno),max(cuatro),
                 sum(cantidad*(uno=marca)) FROM fase3ramas GROUP BY indice ORDER BY indice"""
    assert [tuple(r) for r in db.execute(sql)] == esperadas
    assert not db.execute("""SELECT 1 FROM fase3ramas
        WHERE uno!=tres OR cinco!=doce OR cuatro>demora OR marca!=indice-4""").fetchone()
    for h,n,_,a,b,_ in esperadas:
        for serie,fin in [('abc_plazos_tres',a), ('abc_plazos_cuatro',b),
                          ('abc_plazos_cinco',b), ('abc_plazos_doce',b)]:
            sql = """SELECT plazo,total,huecos FROM fase3variaciones
                     WHERE serie=? AND indice=? AND plazo BETWEEN ? AND ? ORDER BY plazo"""
            puntos = db.execute(sql,(serie,h,fin-1,fin)).fetchall()
            assert len(puntos)==2 and puntos[0][2]>0 and tuple(puntos[1])==(fin,n,0)
        for serie,fin in [('abc_demora_cuatro',h-41), ('abc_marca_final',h-4)]:
            sql = """SELECT plazo,formula FROM fase3variaciones
                WHERE serie=? AND indice=? AND plazo BETWEEN ? AND ? ORDER BY plazo"""
            puntos = db.execute(sql,(serie,h,fin-1,fin)).fetchall()
            assert [tuple(r) for r in puntos] == [(fin-1,0),(fin,n)]
    assert tuple(db.execute("""SELECT A,B,C,D,quedan_inicial,quedan_final FROM fase3abcd
        WHERE serie='abc_optimo' AND indice=107 AND inicial=65 AND plazo=66""").fetchone()) == (
        0,8,0,8,8,0)
    print('OK: primeras fechas, plazos garantizados y testigos físicos hasta H=164.')

    assert not db.execute("""SELECT 1 FROM fase3ramas WHERE
        f1!=uno OR f3!=tres OR f4!=cuatro OR f5!=cinco OR f15!=f5""").fetchone()
    for serie,d,formula,altas in [('tres',2,3,[4]), ('doce',7,972,[1013,1028,1055]),
                                  ('quince',9,8748,[9145,9315,9755])]:
        k = 3**d
        plazos = [0] if d==2 else [0,1,4]
        sql = """SELECT plazo,formula,copa,huecos FROM fase3variaciones
            WHERE serie=? AND indice=107 ORDER BY plazo"""
        filas = db.execute(sql,('abc_libre_'+serie,))
        assert [tuple(r) for r in filas] == [
            (i,formula,n,k-n) for i,n in zip(plazos+[65],altas+altas[-1:])]+[(66,k,k,0)]
        # En fecha cero, con J=1 sólo entra n=2 mod 3. Para J=5 se suma n=4 mod 9.
        casos = db.execute("""SELECT resto,formula,copa FROM fase3clases
            WHERE serie=? AND indice=107 AND plazo=0""",('abc_libre_'+serie,))
        for t,f,c in casos:
            n = 6190647521217374363920795327483+(int(t)<<107)
            assert f==int(n%3==2 or (d>2 and n%9==4))
            if d==2:
                assert c==int(n%3==2 or n%9==4)
    print('OK: física por levantamiento y tres comparaciones con j libre.')

def verificar_arbol(db,puntos,firmas=False,margen=None):
    from arbol_fase3 import ESCALA,FIRMAS,MARGENES,buscar,leer,margenes
    reglas = FIRMAS if firmas else ESCALA
    inicial = 26
    if margen:
        reglas = {margen:MARGENES[margen]}
        inicial = margenes.CORTES[0]
        firmas = True
    tabla = 'fase3firmas' if firmas else 'fase3arbol'

    nfilas = 0
    for fecha,h in db.execute('SELECT DISTINCT fecha,indice FROM '+tabla):
        datos = leer(db,fecha,h,firmas)
        if margen:
            datos = margenes.proyectar(datos,margen)
        valores = [(0,0,0)]
        for r in datos:
            nivel,a,b,s,u,v,w = r
            assert (a or b) or s
            assert a<len(valores) and b<len(valores)
            if s:
                if margen:
                    assert u==nivel and 0<w<=v<=10001 and w<=8965
                else:
                    assert u==nivel and w<=v<=u and v<=h-41
            valores.append((nivel,a,b))
        for v in puntos:
            if (v['serie'] not in reglas or v['fecha']!=fecha or v['indice']!=h):
                continue
            nfilas += 1
            f,c = reglas[v['serie']]
            p = v['plazo']
            # El peso de un nodo es la suma de los pesos de sus hijos.
            # Si se bifurcan los resultados, se hereda la mayor longitud
            # de prefijo compartido con distinta respuesta.
            acumulados = [(0,0,0,0,0)]
            for fila in datos:
                i,a,b,s = fila[:4]
                if s:
                    valor = s,s*(fila[f]<=p),s*(fila[c]<=p),0,0
                else:
                    x,y = acumulados[a],acumulados[b]
                    t,u,w = (x[j]+y[j] for j in range(3))
                    valor = (t,u,w,max(x[3],y[3],i+1 if 0<u<t else 0),
                             max(x[4],y[4],i+1 if 0<w<t else 0))
                acumulados.append(valor)
            assert acumulados[-1] == tuple(v[k] for k in (
                'total','formula','copa','bits_formula','bits_copa'))
            assert v['ambas']==v['formula'] and v['bits_union']==v['bits_copa']
            sql = """SELECT antes,despues,primero FROM fase3movimientos
                     WHERE serie=? AND fecha=? AND indice=? AND plazo=?"""
            for s,t,r in db.execute(sql,(v['serie'],fecha,h,p)):
                [(rr,_,fila)] = buscar(datos,int(r))
                assert str(rr)==r
                assert s==(fila[f]<=inicial)+2*(fila[c]<=inicial)
                assert t==(fila[f]<=p)+2*(fila[c]<=p)
    assert nfilas==sum(v['serie'] in reglas for v in puntos)
    if margen:
        assert nfilas==12*len(margenes.CORTES)
        print('OK: cortes en diezmilésimas',margen,nfilas)
        return
    if firmas:
        sql = "SELECT plazo,ganancia FROM fase3variaciones WHERE serie='abc_quinto_4232' AND indice=164"
        diferencias = dict(db.execute(sql))
        assert [diferencias[k] for k in (71,72,90,91,93,112)]==[0,4912,4912,5008,240,0]
        print('OK: dos restos del quinto paso',nfilas)
        return
    assert tuple(db.execute("""SELECT total,formula,copa,huecos,bits_formula,bits_copa
        FROM fase3variaciones WHERE serie='abc_escala_cinco' AND indice=256
        AND plazo=195""").fetchone()) == (
        7841782021137826515,7841782021122946619,7841782021135456595,2369920,175,175)
    print('OK: cobertura y precisión por árbol de paridades',nfilas)


def verificar_elevaciones(db):
    for h,n,modulo,salto,par in [(145,204,62,9,97),(164,6018,2305,368,4155)]:
        bases = {int(r) for r, in db.execute('''SELECT resto FROM fase3ramas
            WHERE indice=? AND uno=indice-4 AND cantidad=1''',(h,))}
        filas = db.execute('''SELECT resto,par,modulo,salto,exacto FROM fase3elevaciones
            WHERE indice=?''',(h,)).fetchall()
        assert len(bases)==len(filas)==n
        for r,a,b,c,d in filas:
            t,x = divmod(int(r),1<<(h-4))
            bases.remove(x)
            assert 0<=t<16 and d==0 and c==int(t==0)
            for s in range(3):
                assert (a<=s)==(t+16*s>=(h-4+5)//6)
                assert (b<=s)==(t+16*s>=(h-4+29)//30)
        assert not bases
        for serie,esperado in [('elevacion',(0,n-par,n-modulo,n)),
                               ('salto',(n-modulo,n,n-salto,n)),
                               ('umbral',(n-salto,n,n,n))]:
            fila = db.execute('''SELECT A,B,C,D FROM fase3abcd
                WHERE serie=? AND indice=? AND plazo=1''',('abc_'+serie,h)).fetchone()
            assert tuple(fila)==esperado
    print('OK: cuatro reglas para los levantamientos de 6222 clases terminales.')
