# Vicuñas y Leonas · Del periodo de un ciclo a la comparación de dos caminos

F4-206 a F4-212 · [Producto](PRODUCTO.md) · [Flujo](FLUJO.md) ·
[Mayoría conjunta](EXPONENTES.md) · [Los 373 bits](PENDIENTE.md).

**Resultado condicional comprobado en Lean.** Usamos resultados del
[trabajo de Rahil Banthia sobre ciclos](https://github.com/anotb/collatz-density/tree/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles).
Su cota de periodo permite alargar la prueba de mayoría. Además se
pueden aplicar sus controles de alturas a **dos recorridos abiertos**
que se reúnen. El recorrido de un supuesto mínimo podría ser inyectivo.
La prueba de la segunda aplicación no presupone una vuelta.

## Qué se cuenta

Para enteros positivos usar \(T(x)=x/2\) en el par y
\(T(x)=(3x+1)/2\) en el impar, continuando tras 1. Sean \(x>1\)
el mínimo de su clase de reunión e \(y>0\) cualquier visitante.
En el punto \(T^j x=T^l y\), con \(j,l\ge0\), definir
\[
 w=w_j(x),\qquad v=w_l(y),\qquad h=j-l,\qquad d=w-v.
\]
El peso cuenta las entradas impares anteriores al destino. Las
diferencias son enteros con signo. Se admite \(x=y\). El mínimo
impone \(y\ge x\) y lo mismo para todo punto de su recorrido.
Los resultados imponen condiciones necesarias a un posible mínimo
ajeno a 1. No se conoce ninguno.

Escribir
\[
 \begin{array}{rclcrcl}
 P_0&=&683381996816440,&&Q_0&=&431166034846567,\\
 p&=&766512153894657,&&q&=&483615324366283,\\
 P&=&P_0+8p=6815479227973696,&&Q&=&Q_0+8q=4300088629776831 .
 \end{array}
\]
Así \(Pq-Qp=P_0q-Q_0p=1\) y
\(p/q<\log_2 3<P/Q<P_0/Q_0\).

| Hipótesis externas | Conclusión |
|---|---|
| Descenso bajo \(2^{48}\) y lote A, \(v\le519686666000000\) | \(Q_0h-P_0d\le1\) |
| Descenso bajo \(2^{64}\) y lotes A a G | \(Qh-Pd<19{,}33+637v/10^{18}\) |
| Los mismos, \(y=T^j x,\ l=0\) | \(Qj\le P w_j(x)+19\) para todo \(j\) |
| Los mismos, \(v\le10470000000000000\) | Si \(-83130157078217<h<600251839738223\) y \(h\ne0\), \(2^j3^v<2^l3^w\) |
| Los mismos, \(|h|\le400\) | La comparación estricta para \(h\ne0\) llega a \(v\le 2\cdot10^{28}\), o \(5\cdot10^{28}\) si \(h>0\). Para \(h=0,\ v\le5\cdot10^{28}\), queda \(v\le w\). |

El [enunciado externo](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof/CycleResult.lean)
usa `SmallDescent 64` y `Collatz.ReturnChecks`. El primero pide que
cada impar \(1<z<2^{64}\) alcance algún valor menor. Las siete
comprobaciones piden bajar de \(2^{48}\) en hasta 2048 pasos de
\(T\) en las muestras seleccionadas. La primera fila usa solo el
lote A y una versión menor de la primera hipótesis. En ninguna fila
se asume Collatz para enteros arbitrarios.

## F4-206. Qué aporta el primer impar

Usar logaritmo natural. Con
\(\ell=\log(2)/Q_0,\ \eta=P_0\ell-\log3>0\), escribir
\[
 g(z)=\mathbf 1_{z\ {\rm impar}}\log(1+1/(3z)),\qquad
 C(z,k)=\sum_{i<k} g(T^i z)-\eta w_k(z).
\]
La identidad del sumando impar de [Producto](PRODUCTO.md) da
\[
 C(z,k)=\log(T^k z)-\log z-\ell(P_0w_k(z)-Q_0k).
\]
En [Flujo](FLUJO.md) se sumaban los \(g\) sobre componentes.
Aquí se resta una tarifa por impar y se compara en un mismo destino.

El mínimo \(x\) es impar porque un par llega a su mitad.
Por descenso corto, \(x\ge2^{48}\). Poner \(a=Tx\), que es unidad
módulo 3 aunque \(x\) no lo sea. Para \(j\ge1\), el resultado
[`any_prefix` de Banthia](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof/src/OpenPrefix.lean)
y su cota de potencial dan
\[
 C(a,j-1)<\ell+\log(1-3/(2a))+600119\eta .
\]
La primera entrada paga \(g(x)-\eta\). Como
\((1+1/(3x))(1-3/(2a))=1-2/(3x)<1\), se obtiene
\[
                    C(x,j)<\ell+600118\eta .                     \tag{1}
\]
Vale también en \(j=0\). El visitante cumple \(C(y,l)\ge-\eta v\)
por positividad de los sumandos. Restar en la cita y usar \(y\ge x\)
da
\[
 \ell(Q_0h-P_0d)<\ell+\eta(v+600118).
\]
Para el primer límite de la tabla,
\(\eta(519686666000000+600118)<\ell\). Por integridad,
\(Q_0h-P_0d\le1\). Véanse [PrecioVisitante](lean/PrecioVisitante.lean)
y [RelojesCercanos](lean/RelojesCercanos.lean).

## F4-207. Dos relojes muy próximos

Poner \(H=2P_0-p=600251839738223\) y
\(D=2Q_0-q=378716745326851\). Para \(r=Q_0h-P_0d\le1\)
y \(t=Hd-Dh\),
\[
           h=Hr+P_0t,\qquad d=Dr+Q_0t .
\]
Si \(h>0\), necesariamente \(t\ge0\). Se obtiene \(Dh\le Hd\),
con igualdad solo para \((h,d)=(H,D)\). Si \(0<h<H\), entonces
\(r\le-1\). Así \(qh<pd\), pues para \(d<q\) se usa
\(Q_0(qh-pd)=qr+d\) y para \(d\ge q\) basta \(h<H<p\).
Como \(p/q<\log_2 3\), se sigue \(2^h<3^d\).

Si \(H-P_0<h<0\), el caso \(r=1\) es imposible por la fórmula
de \(h\). Con \(r\le0\) se tiene \(d\ge Q_0 h/P_0>h/\log_2 3\).
Para \(h=0\) basta \(r\le1\) para concluir \(d\ge0\).
Se han quitado las restricciones de proporción \(18l\le17j\) de
[F4-160](PENDIENTE.md) dentro del rango indicado, al precio de usar
los datos externos. [PendienteCercana](lean/PendienteCercana.lean) ·
[PotenciasCercanas](lean/PotenciasCercanas.lean) ·
[RelojInverso](lean/RelojInverso.lean).

## F4-208. Lo que aporta el periodo al criterio de mayoría

Una vuelta de \(n\) pasos de \(T\) y \(k\) entradas impares
equivale a \(n+k\) pasos clásicos, con \(k\) operaciones \(3z+1\)
y \(n\) divisiones. La [traducción](lean/ConexionCiclos.lean)
es por inducción. La [cota de Banthia](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/README.md)
es \(Q\) impares, \(P\) divisiones y \(P+Q=11115567857750527\)
pasos clásicos como mínimos simultáneos para una vuelta positiva
ajena a \(1,4,2\). Se usa la primera cifra. Es aplicable a una vuelta
que comience en cualquier fecha de la ruta de \(x\), cuyos sitios
son al menos \(2^{64}\) bajo las hipótesis completas.

En [F4-88](EXPONENTES.md) dos exponentes que compartan un centro
darían una vuelta con tantos impares como su diferencia. Tomar
\(X=2^{64}\), \(R=Q\), \(K=\lfloor(m-1)/2\rfloor\),
\(q_R=\lfloor\sqrt{18KR}\rfloor\). Se cumple \(R+2\le X\).
Por [`bloque_largo`](lean/BloqueDeCiclos.lean), bajo las dos entradas
de Banthia, Collatz equivale a que **para cada** \(m\ge X\) de los
6800 padres haya fechas comunes \(H,J\), \(J>0\), con más de
\(R3^J/2\) aciertos en las \(R\) filas de [la misma prueba](EXPONENTES.md).
En ella el socio \(M\) ha de cumplir \(3M T^h m<q_R T^h n\).

Frente al bloque anterior de 10781274 filas, para un mismo \(m\)
el cociente de las raíces antes de redondear está entre 19971 y 19972.
También crece el número de parejas que se exige cubrir. Queda abierta
la existencia de esa mayoría para cada origen.

## F4-209. Intercalar controles en un camino abierto

En lo sucesivo suponemos el descenso bajo \(2^{64}\) y los siete
lotes. Volver a \(a=Tx\) y escribir \(v_i=w_i(a)\),
\[
 b_i=\frac{\log a+C(a,i)}{\ell},\qquad
 \beta=1+10^{-8},\qquad e=1925/10^{18}.
\]
Todo entero positivo que alcance algún sitio de la ruta de \(a\)
pertenece a la clase del mínimo y vale al menos \(x\ge2^{64}\).
Esto da `Tall`, incluyendo las entradas que se acercan desde otras
ramas. También da `High`.

Se utilizan las alturas enteras \(D_i\) de Banthia. En su notación
\(D_i=B(T^i a)+Q_0i-P_0v_i\), donde \(B\) es el mínimo de las
alturas ajustadas sobre los historiales que admite su tabla. Nos
bastan las propiedades siguientes.

1. [`lower`, `upper` y `loss`](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof/src/BoundedClock.lean)
   dan \(D_0\le b_0\), \(b_j<D_i+\beta\) para \(j\ge i\),
   y \(b_j\le b_i+e(v_i-v_j)\) para \(j\le i\).
2. [`successive_from`](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof/src/LeadSwitch.lean)
   da un \(0\le c<Q_0\) tal que para cada entero \(m\ge0\) se
   cumple `Ready` en \(D_0-8m,\ c+mQ\). En particular existe
   un \(i\) con \(D_i\le D_0-8m,\ v_i\le c+mQ\).
3. Desde cada una de esas fases, `rebase` y
   [`DoubleRate.drop`](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof/src/DoubleRate.lean)
   ofrecen para \(s=2,3,4\) un \(i\) con
   \(D_i\le D_0-8m-s,\ v_i\le c+mQ+t_s\),
   \(t_s=550000000000000s+5500136\).
   Para \(s=8\) y \(t_8=Q\) sirve la siguiente fase del punto 2.

[FechasDeControl](lean/FechasDeControl.lean) usa las mismas filas
`first_rows` y `last_rows` del módulo `CycleResult`. Se abren por
nombre con `open private` en la revisión fijada. No se añade una
premisa sobre esas filas.

Queremos acotar \(Q(b_j-b_0)+8v_j\). Si \(v_j<c\), usar el primer
punto con \(i=0\). En otro caso escribir \(v_j=c+mQ+r\),
\(0\le r<Q\), y elegir el primer \(s\) de la lista con \(r\le t_s\).
**La posición del testigo \(i\) respecto de \(j\) es libre.**
Si \(i\le j\) usar \(b_j<D_i+\beta\). Si \(i>j\), usar primero la
pérdida hasta \(i\) y después \(b_i<D_i+\beta\). En ambos casos
\[
 b_j-b_0<\beta-8m-s+e(t_s-r).
\]
Al multiplicar por \(Q\) y sumar \(8v_j\), los términos en \(m\)
se cancelan. Queda como cota
\[
     Q\big(\beta+e(t_s-r)-s+8r/Q\big)+8Q_0 .
\]
La expresión es afín en \(r\). Los dos extremos dan los siguientes
máximos por exceso para \(e(t_s-r)-s+8r/Q\).

| \(s\) | \(t_s\) en impares | Cota |
|---:|---:|---:|
| 2 | 1100000005500136 | 0,117500011 |
| 3 | 1650000005500136 | 0,105219458 |
| 4 | 2200000005500136 | 0,128454181 |
| 8 | 4300088629776831 | 0,135609506 |

[EntreFechas](lean/EntreFechas.lean) comprueba
\(Q(b_j-b_0)+8v_j<8334000000000000\) para todo \(j\).
Esta estimación usa las cuatro fechas aunque el destino nunca
regrese a un valor anterior.

## F4-210. La desigualdad sin tope en los dos relojes

Multiplicar el resultado por \(\ell\). Para reincorporar el primer
impar sirven \(Qg(x)\le10^{11}\ell\), por \(x\ge2^{64}\) y
\(\log(1+t)\le t\), y \(Q\eta>8\ell\). Así
\[
           Q C(x,j)+8\ell w < 8334100000000000\ell .              \tag{2}
\]
El caso \(j=0\) es inmediato. En el visitante la expresión análoga
está acotada inferiormente por \(-(Q\eta-8\ell)v\).
Al restar, usar \(\log(y/x)\ge0\) y \(QP_0-PQ_0=8\).
De (2) resulta
\[
 \begin{aligned}
 Qh-Pd
 &<8334100000000000/Q_0+(P-Q\log_2 3)\,v\\
 &<19{,}33+637v/10^{18}.                                        \tag{3}
 \end{aligned}
\]
En particular, \(Qh-Pd\le19\) mientras \(v\le10^{15}\).
Al tomar como visitante el destino, de peso cero, queda
\(Qj\le P w_j(x)+19\) para cada prefijo.
[EntradaAlta](lean/EntradaAlta.lean) ·
[PrecioAbierto](lean/PrecioAbierto.lean) ·
[EncuentroAbierto](lean/EncuentroAbierto.lean).

## F4-211. Dónde puede cambiar el signo

Poner \(V=Qh-Pd,\ u=qh-pd\). Para \(v\le10470000000000000\),
(3) da \(V\le25\). De nuevo hay una base entera
\[
             h=Pu-pV,\qquad d=Qu-qV .
\]
Si \(V>0\) y \(h>-83130157078217\), se tiene \(u\ge1\).
Para \(u=1\) resulta \(V\le8\), y para \(u=2\), \(V\le17\).
Para \(u\ge3\) basta \(V\le25\). En los tres casos
\(h\ge600251839738223\) y \(2V\le17u\). En particular,
para todo \(h>0\), \(Dh\le Hd\), también si \(V\le0\).

Por tanto dentro de la franja estricta de la tabla inicial se tiene
\(V\le0\). Si \(h<0\), de \(d\ge Qh/P\) y \(P/Q>\log_2 3\)
sale \(h\log2<d\log3\). Si \(0<h<H\), entonces \(u<0\):
de ser \(u\ge0\), la fórmula de \(h\) fuerza \(u=0\), y un
\(h>0\) sería al menos \(p\). Usar \(p/q<\log_2 3\).
Así \(2^j3^v<2^l3^w\) para todo desfase no nulo en la franja.
Al permitir \(V=26\), el par con \(u=3\) ya da
\(h=517121682660006\). Estos ejemplos delimitan el argumento de
enteros. No certifican que los pares aparezcan en una órbita.
[BandaDeRelojes](lean/BandaDeRelojes.lean) ·
[PendienteAbierta](lean/PendienteAbierta.lean).

## F4-212. Fechas separadas por hasta 400 pasos

La restricción de peso puede relajarse mucho en una franja pequeña.
Escribir
\[
 (h,d)=a(317,200)+b(-84,-53),\qquad
 a=53h-84d,\qquad b=200h-317d .
\]
Entonces \(V=32250044516227a+12954181352084b\).
Si \(V>0\) y \(-401<h<401\), ambos coeficientes son no negativos.
En efecto, \(a<0\) obligaría a \(b>0\), luego \(h\le-401\).
Análogamente \(b<0\) obligaría a \(a>0\), luego \(h\ge401\).
Con \(h\ge0\) se requiere además \(a\ge1\).

Por (3), \(v\le2\cdot10^{28}\) implica \(V<12954181352084\),
y \(v\le5\cdot10^{28}\) implica \(V<32250044516227\).
En los respectivos intervalos \(V\le0\). Se concluye como en F4-211,
con \(d\ge0\) si \(h=0\).
[CuatrocientasFechas](lean/CuatrocientasFechas.lean) ·
[EncuentrosDePadres](lean/EncuentrosDePadres.lean).

La aplicación cubre los desfases de las pruebas a 373 bits adicionales.
Para \(1\le i\le400\), todos los enteros
\[
 \left\lfloor\frac{4961i}{7863}\right\rfloor,\quad
 \lfloor Q_0 i/P_0\rfloor,\quad \lfloor qi/p\rfloor,\quad
 \lfloor Qi/P\rfloor,\quad \lfloor i\log_3 2\rfloor
\]
coinciden. El cambio de pendiente por sí solo deja intactos los
cortes de [F4-156](ALTURA.md). Lo que se gana es un margen para
visitantes muy largos y para fechas cercanas en cualquier punto
del recorrido.

## Reproducción y alcance

* [Comprobación independiente](control/margenCiclos.py) y
  [salida](evidencia/margenCiclos.csv). Se encierra el logaritmo
  con 42 términos de las series de \(\log(3/2)\) y \(\log(4/3)\),
  se evalúan los extremos de la tabla, se invierte la congruencia
  de cada defecto y se cotejan ambos mapas en los primeros 4096
  enteros hasta la fecha 80. Para comprobar los pisos se comparan
  potencias enteras.
* [Control de Lean](control/ciclosBanthia.py) · [axiomas](evidencia/ciclosAxiomas.txt)
  · [enunciados](evidencia/ciclosEnunciados.txt).
  Se fija la revisión externa `d104e8cc9b8bd33614faaa736a50347ec5e76ca7`
  de `anotb/collatz-density` y la de Mathlib
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Este cálculo de ciclos
  es adicional a la [compilación de densidades](../zorro20261213/cruce20261218/CIERRE.md).
* El control de [trabajos publicados](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/check.py)
  verifica la integridad de los lotes y las 447 longitudes candidatas
  hasta \(2\cdot10^{17}\) pasos clásicos. Los 4595 trabajos informan
  de 39052455425844 comprobaciones sin pendientes. Un origen puede
  aparecer varias veces. El cotejo local no vuelve a ejecutar esas
  búsquedas ni la verificación de descenso bajo \(2^{64}\).

Desde esta carpeta, usar las rutas de la fuente externa, de la
biblioteca compilada, de los dos directorios de objetos de
[fase 3](../zorro20261213/cruce20261218/CIERRE.md) y de una carpeta
nueva de trabajo. El modo `--solo-recibo` requiere solo `--ciclos`.

```bash
python3 -B -I control/margenCiclos.py | cmp evidencia/margenCiclos.csv -
python3 -B -I control/ciclosBanthia.py --ciclos "$ciclos" \
    --biblioteca "$biblioteca" --externo "$externo" --local "$local" \
    --destino "$destino"
```
