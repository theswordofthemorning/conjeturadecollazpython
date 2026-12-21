# Codex B · Cuándo se separan los cinco padres de una cabecera

20 de diciembre de 2026 · HP · [Los 6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt) · [Precio de un pase](../../depuracion/fase4_20261218/FIN_DE_RACHA.md) · [Energía](../CodexBGlobal/CodexBGlobal.md)

**Resultado.** Para el cierre por visita directa, la coincidencia
de los cinco árboles binarios es exacta con un presupuesto de
**hasta ocho pasos pares del visitante**. En particular vale con
los tres de la criba original. En la versión de precio de F4-256
vale a cualquier profundidad. Para exigir además un visitante menor
desde el primer representante se comprueba aquí hasta 373 bits
bajo el padre. El **noveno par** ya permite una diferencia, en
la generación 7, cabecera 54383. Sin tope de pares es la primera
generación en que aparece una diferencia en los 1360 grupos.

Los presupuestos se aplican al camino del visitante hasta su reunión.
Se permite cerrar en una fecha anterior al corte. Se mantienen los
dos tritos absolutos del padre. No se incluyen tritos nuevos, pases
a otros destinos, ni esperas de plazo variable por entero. Las
afirmaciones globales combinan prueba escrita y recuento exacto
externo. La separación concreta está demostrada en Lean.
El resultado explica una simetría y su límite. No se contabiliza
una nueva retirada en la unión vigente.

## 1. La primera separación, verificable directamente

Usamos \(T(x)=x/2\) en par y \((3x+1)/2\) en impar, incluso después
de 1. Sea \(w_j(x)\) el número de entradas impares entre las fechas
0 y \(j-1\). Raíz → padre \(P_r(t)=r+589824t\), \(t\ge0\) →
subfamilia con \(t=s+128q,\ q\ge0\), siete bits bajo el padre.
Los cinco orígenes de la tabla tienen las mismas 23 paridades
`11110110110010110101101`, de izquierda a derecha.

| Padre r | s | Primer origen x | Pase directo a fecha 23 con dos tritos |
|---:|---:|---:|:---|
| 119919 | 30 | 17814639 | Ausente |
| 185455 | 101 | 59757679 | Ausente |
| 316527 | 115 | 68146287 | Ausente |
| 513135 | 72 | 42980463 | Ausente |
| 578671 | 15 | 9426031 | Presente |

Para el último, con \(x=9426031+75497472q\), sirve
\[
 y=8378695+67108864q=(8x+7)/9,\qquad
 T^{26}y=T^{23}x=16123448+129140163q,\qquad 0<y<x.
\]
Los pesos son 17 y 15 respectivamente. El visitante usa nueve pares.
[CodexBSeparacion.lean](CodexBSeparacion.lean) demuestra la identidad
y el orden para todo q, que ocho pares no bastan, que hasta la fecha
22 no hay pase y que en los otros cuatro no hay pase hasta la 23
con cualquier número de pares. La ausencia se comprueba recorriendo
en el núcleo las dos posibles inversiones, y se traslada al resto
de la progresión. El límite de la búsqueda se deduce del precio.
No se excluye otra clase de reunión.

El [censo por representantes](CodexBSiete.cpp) y el [censo por
palabras](CodexBPalabras.py) coinciden en la [tabla completa](CodexBSiete.txt).
Cada grupo corresponde a una cabecera y una de las \(2^g\)
prolongaciones binarias. A \(g=7\), 76108 grupos tienen pase en
los cinco, 97971 en ninguno y uno se separa. A \(g=0,\ldots,6\)
ninguno se separa. Aquí no se restringe el número de pares.
La persistencia de D permite consultar sólo la última fecha.
El primer programa examina cada representante de cada grupo.
El segundo conserva las palabras sin pase y ahorra cinco búsquedas
si ya hay pase sin gastar tritos. Una última inversión que desanda
el último paso de x implicaría una visita en la fecha anterior.

## 2. Qué se transporta y qué falta probar

A fecha \(J=16+g\), los homólogos son los cinco restos iniciales
con el mismo x módulo \(2^J\). Si \(r=h+2^{16}c\), el parámetro
del otro padre se toma como
\[
 t'\equiv t+(c-c')9^{-1}\pmod {2^g}.
\]
Esta transformación conserva el árbol y puede cambiar el menor
parámetro abierto.

En una reunión \(T^dy=T^jx\), poner \(p=w_d(y)\), \(w=w_j(x)\),
\(c_y=d-p,\ c_x=j-w\). La traducción de x por \(2^j a\) y de y
por \(2^d b\) mantiene la reunión si y sólo si \(3^p b=3^w a\).
Así, para \(p>w\) se exige \(3^{p-w}\mid a\). Con \(p\le w\)
cualquier a sirve. Por ejemplo, para todo entero \(a\ge0\),
\[
 T^{19}(212383+2^{19}a)=T(143521+2\cdot3^{11}a)
                       =215282+3^{12}a .
\]
También vale el orden. Es una única identidad para una subfamilia
a tres bits de cada uno de los cinco padres con cabecera 15775.
[CodexBTransporte.lean](CodexBTransporte.lean) demuestra estos hechos.

Un pase directo de precio con techo B de pares a fecha j requiere
\(T^dy=T^jx,\ p\le w+u,\ c_y\le B\) y
\[
             \lambda=2^{d-j}3^{w-p}\le1,
       \qquad \lambda=1\ \Longrightarrow\ y<x.
\]
Usamos \(u=2\) para el padre y \(u=0\) para el ensayo transportable.
La existencia sólo depende de x módulo \(2^j3^u\), también bajo el
techo B, por el lema conPares_clase. La traslación inversa conserva
un origen no negativo por la cota estricta de FranjaPalabras. El
destino positivo excluye y igual a cero.

Sea el primer j con pase entre 0 y J. Para los 6800 padres es \(j>16\).
En efecto, no hay pase directo a 16 ni siquiera sin techo de pares,
según las dos inversiones independientes. Cualquier pase anterior
habría persistido sin techo hasta 16. Basta demostrar que para
\(B\le8\) hay un pase con \(p\le w\) en esa primera fecha. Eso
iguala a todos los homólogos, pues todos los ensayos con \(u=0\)
se transportan de ida y vuelta.

## 3. Sólo quedan dos precios en los que podrían separarse

Si \(3^w<2^j\), basta el propio destino con d igual a cero.
En el otro caso \(3^{w_i(x)}\ge2^i\) hasta j por minimalidad.
Elegir el menor d entre los pases a ese destino con el techo B.
Es positivo. Todo sufijo propio tendría precio al menos uno, ya
que recortando el visitante se conserva el presupuesto de pares
y tritos. En la notación de [CodexBGlobal](../CodexBGlobal/CodexBGlobal.md),
\[
 R_i(z)=2^i/3^{w_i(z)},\qquad E_l(z)=\sum_{i<l,\,T^iz\ {\rm par}} R_i(z).
\]
Así \(R_i(y)\le\lambda\) para \(1\le i\le d\).
El primer paso es impar y \(2/3\le\lambda\le1\).
Si \(e=p-w>0\), los dos tritos dejan sólo
\[
 (e,d-j,\lambda)=(1,1,2/3)\quad\text{o}\quad (2,3,8/9).
\]
Por tanto \(c_y=c_x+e-1\). En particular un primer pase así usa
a lo sumo siete pares de x cuando \(e=2\) y \(B\le8\).

La identidad \(R_l(z)(T^lz+1)=z+1+E_l(z)\) da
\[
 y+1=\lambda(x+1+E_j(x))-E_d(y),\qquad
 0\le E_j(x)\le c_x/2,\qquad 0\le E_d(y)\le\lambda c_y/2 .
\]
En efecto cada entrada par aporta la mitad del R siguiente.
Si \(x=r+589824t\), escribir
\(y=y_0+2^{16+2e-1}3^{2-e}t\). Necesariamente
\[
 \lambda(r+1)-1-4\lambda\le y_0\le
       \lambda(r+1)-1+\lambda(9-e)/2.
\]
El extremo inferior es positivo porque \(r\ge27\).
Los primeros 16 pasos de x y \(16+2e-1\) de y quedan fijados.
Tras imponer el piso del visitante y los límites de pares hay
**565** candidatos con e igual a 1 y **825** con e igual a 2.

## 4. Un cálculo finito para todas las profundidades

Alinear los sitios \(X=T^i x,\ Y=T^{i+2e-1}y\), comenzando en
\(i=16\). Si se han consumido u pares en x y v en y, reservar
\(a=8-(e-1)-u,\ b=8-v\) pares adicionales. Se usa 8 incluso si
el presupuesto real es menor. Definir
\[
     g=a-b,\qquad D=3^{(-g)_+}(X+1)-3^{g_+}(Y+1).
\]
Aquí \(g=w_i(x)-w_{i+2e-1}(y)+e\). Los términos en t se cancelan
en D al inicio. Al reunirse con los pesos exigidos, \(g=D=0\).
Se pueden completar los pares sobrantes por pasos pares comunes
**en la recurrencia algebraica**, que conserva la igualdad.
Para obtener una condición necesaria no se exige que esos pasos
de relleno sean las paridades reales del sitio final.

Sean \(s,t'\) las siguientes paridades de X e Y. Se tiene
\(t'\equiv s-D\pmod2\). Poner \(a'=a-1+s,\ b'=b-1+t'\),
\(h=a'-b'\) y \(k=s+(-h)_+-(-g)_+\). Un paso da
\[
  2D'=3^kD+3^{(-h)_+}(1-s)-3^{h_+}(1-t'),\quad k\in\{0,1\}.
\]
El [primer programa](CodexBOcho.py) parte de \((a,b,D)=(0,0,0)\).
Para cada a,b invierte las tres transiciones que gastan algún par.
Luego cierra bajo \(D'\mapsto 2D'/3\) mientras sea entero, que invierte
un paso impar común. El valor absoluto disminuye salvo en cero y
en cero no se añade nada. Esto incluye, por inducción en a+b,
cualquier sufijo de cualquier longitud que pueda llegar al objetivo.
En \((0,0)\) los únicos pasos que no gastan pares son impares
comunes, incapaces de llevar un D distinto de cero a cero.

El [segundo programa](CodexBAdelante.py) parte de los 1390 prefijos
y avanza con \(D_* = 3^b(X+1)-3^a(Y+1)\), sin cancelar la potencia
común. Cuando D es nulo y g no lo es, conserva de una sola vez la
posibilidad de cualquier racha de unos comunes hasta el siguiente
par común. En otro estado una racha de unos comunes divide D entre
dos y lo multiplica por tres cada vez. Sin ceros disponibles termina
al agotar la divisibilidad por dos. Cada otra transición consume
algún par. Así se recorren también las longitudes sin cota.

Sólo queda \(r=208639,\ e=2,\ y_0=185455,\ a=4,\ b=2,\ D=12\).
No hay igualdad en la fecha 16 ni 17. Para conservar alguna
posibilidad, tras uno y dos bits los únicos estados son
\((a,b,D)=(3,1,2)\) y \((2,0,-3)\). Los dos bits de x han de
ser ceros y \(t\equiv2\pmod4\). En la fecha 21 del visitante,
\(R_{21}(y)=2^{21}/3^{13}>8/9\), imposible para d mínimo.
El avance obtiene la misma exclusión. Sin el piso posterior
habría una reunión tras el sufijo 0000, que se puede recortar.

Se concluye que para cualquier profundidad el primer pase con
\(B\le8\) ya tiene un representante con \(p\le w\). La separación
de la sección 1 prueba que ocho es el mayor presupuesto uniforme posible.

## 5. Orden desde el primer entero de la subfamilia

En la versión que exige \(0<y<x\) también en pendiente estricta,
comparamos hasta \(J\le389\). Si \(p\le w\) y \(\lambda<1\),
\(\lambda=3^q/2^m\), \(q\ge0,\ m\le389\). El máximo es
\(3^{200}/2^{317}<199/200\), por comparación entera. Los posibles
precios estrictos con \(p>w\) y \(u=2\) son a lo sumo \(8/9\).
Hasta la primera bajada de pendiente, incluida, \(E_j(x)\le195\).
Cada par anterior al último paso aporta a lo sumo un medio, y el
último aporta a lo sumo uno. En \(x\ge39000\),
\[
 y+1\le\lambda(x+1+E_j(x))<x+1.
\]
La igualdad de pendientes ya exige el orden.

Los 441 posibles x menores que 39000 son representantes iniciales
de sus padres. Se calcula hasta la primera bajada de pendiente,
a más tardar en 135. En cada fecha se usa la mayor razón estricta
hasta ese reloj multiplicada por \(2^j(T^jx+1)/3^w\).
Sólo en 27, fechas 27 a 59, hace falta invertir para comprobar
el orden. Se recorre cada visitante permitido, sin techo de pares.
La segunda cuenta comprueba directamente el orden en las visitas
con hasta ocho pares en los 441 casos, deteniéndose en cada rama
al hallar el primer pase. Por tanto, al precio de la primera
fecha se le puede exigir también el orden, incluso en el
homólogo con representante más pequeño. En una progresión la
pendiente del visitante no supera a la del origen, así que este
control incluye todos los enteros posteriores.

## 6. Controles

* [Inversión por presupuestos](CodexBOcho.txt) y [avance](CodexBAdelante.txt).
  Se comparan las 1390 filas iniciales completas.
* [Censo de los primeros cortes](CodexBSiete.txt). En C++ los destinos
  son menores que su paso afín inicial, como se comprueba. Durante las
  inversiones el paso no excede el máximo de \(3^{25}\) y
  \(9\cdot2^{23}(3/2)^{25}\). Incluso duplicando antes de dividir
  cabe en 64 bits. Se repitió también con el control de comportamiento
  indefinido de g++. [Huellas](CodexBHuellas.txt).
* [Lean y axiomas](CodexBLean.txt) con reproducción por leanchecker.
  El teorema global de ocho pares usa los recuentos y la prueba escrita.
  Los dos módulos acreditan el transporte y el ejemplo individual.

```bash
lab="$HOME/lab_A"
dir="$lab/codexB/CodexBTransportes"
bash "$dir/CodexBRepetir.sh" "$lab" "$HOME/trabajoB"
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 python3 -I -B "$dir/CodexBFormal.py" \
    --laboratorio "$lab" --temporal "$HOME/trabajoB"
```
