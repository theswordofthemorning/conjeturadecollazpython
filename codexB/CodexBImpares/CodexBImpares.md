# Codex B · Un solo corte para los tres pases y la salida a todas las bandas

[Fin de racha, F4-257](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)
· [Salida, F4-268](../../depuracion/fase4_20261218/SALIDA_BANDAS.md)
· [Registro de Lean](CodexBLean.txt) · [Control de los enteros](CodexBRevision.txt)

## Resultado para Astra

Se trabaja con las mismas hipótesis locales de las dos fichas.
En el corte de fecha \(J=389,\ W\ge246\), o \(J=390,\ W\ge247\),
se prolonga por N impares. La precisión u se mantiene entre 0 y 16.

Alcance | Tres pases fijos desde | Salida válida desde | Un único N que basta
---|---:|---:|---:
[F4-257 y F4-268](../../depuracion/fase4_20261218/SALIDA_BANDAS.md) | 416 | 264 | 416
[Demostrado en Lean](CodexBSalida.lean) | 240 | 240 | **240**
[Prueba escrita y dos recuentos de cada tabla](CodexBRepetir.sh) | 219 | 225 | **225**

* Al seguir leyendo unos permanecen fijos, por separado, el pase
  directo D y los auxiliares L y R. Esto permite decidir el resultado
  de prolongar indefinidamente esa racha concreta.
* Si siguen los bits \(0a\), **ninguna banda de índice positivo
  admite pase**. La banda de índice cero admite uno exactamente si D
  o el lado escogido lo admitía antes de esa salida. Si falta el
  cierre se puede elegir a para dejarlas todas libres.
* Las dos afirmaciones valen para cada N posterior. En
  [CodexBSalida.lean](CodexBSalida.lean), `efecto` da la proposición
  completa. `doscientasCuarenta` es incondicional.
  `doscientasVeinticinco` tiene dos hipótesis finitas explícitas.
  [CodexBTresPases.lean](CodexBTresPases.lean) da la primera parte
  por separado para 240 y 219.

Raíz → padre \(P_r(t)=r+589824t,\ t\ge0\) → subfamilia a
\(J-16\) bits y \(b=u-2\) tritos de t cuando \(2\le u\le16\).
Con J=389, la prueba conjunta con N=225 examina 598 bits de t y
la salida termina en 600. Con N=240 son 613 y 615. En ambos casos
se mantienen los b tritos. Se acorta la prueba de una racha.
**El porcentaje a 373 bits permanece igual.** Las esperas de
[F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md) siguen siendo
un obstáculo para todo método que exija un plazo máximo del origen
por casilla.

## Definiciones

T divide el par por dos y lleva el impar a \((3x+1)/2\), incluso tras 1.
Se cuentan los impares de entrada en los pasos 0 a \(j-1\). A un
destino de peso efectivo v y fecha j hay pase si algún \(y\ge0\),
con \(p=w_d(y)\le v+u\), lo alcanza en d pasos y
\(2^d3^v\le2^j3^p\). En empate se exige \(y<x\). Son las mismas
condiciones de [PrecioLibre](../../depuracion/fase4_20261218/lean/PrecioLibre.lean).
La retirada física requiere además un positivo menor.

Si \(Z=T^{J+N}x\), se miran \(Z,\lfloor Z/3\rfloor,3Z+(Z\bmod3)\)
con pesos \(W+N,W+N-1,W+N+1\). Para un sitio Y, la banda de índice
h contiene los enteros \(3^h(Y+1)-M\) con \(1\le M\le2^h\).
Se suma h al peso del destino. En la salida \(Y=T^2 Z\) y
\(a=T Z\bmod2\), con \(Z\) par. El lado elegido es L si \(a=0\),
R si \(a=1\). Por elevación y el teorema chino de los restos, las
subfamilias con cualquiera de esas dos terminaciones existen.

La pregunta nació al estudiar los nueve visitantes de Frosio Roncalli,
[manuscrito VI, sección 6](https://doi.org/10.5281/zenodo.25445469), en la
copia del HP. La reducción a suficiencia del peso, las nuevas cifras
y sus pruebas son cálculos del laboratorio.

## 1. El sufijo necesario se corta por impares

Suponer que un visitante llega a \(Y\), con \(3^q\mid Y+1\), que
usa al menos q impares y a lo sumo s pares, y que su último paso es
par. Se toma el sufijo más corto que contiene q impares. Si su
longitud es L, empieza en v y \(Y+1=3^q a\), poner
\[
                        U=2^L a-v>0 .
\]
La positividad sigue de \(3^q v\le2^L Y\).
El mapa F divide al par por dos y lleva al impar a \((3U-1)/2\).
En las primeras L entradas, F desde U y T desde v tienen las mismas
paridades, y al cabo de L pasos la suma es \(3^q a\). Luego
\(F^L U=1\). Ésta es la primera llegada porque 1 es fijo en F y
el último paso es par. Se han usado exactamente q impares y a lo
sumo s pares. [Demostrado en Lean](CodexBCorteImpar.lean), `refleja`
y `ultimo`. No se necesita divisibilidad por \(3^L\).

Llamar \(Q(s)\) al número siguiente al máximo de impares antes de
la primera llegada a 1 por F, permitiendo a lo sumo s pares. Si
\(q\ge Q(s)\) la llegada anterior es imposible. Bajo los precios
de F4-257 con \(j+9\le v+s\), la prolongación por \(q+1\) unos
obliga a tener al menos q impares. En efecto \(2^{j+2}<3^{v+2}\)
y un visitante con p impares no puede tener ganancia mayor que
\((3/2)^p\). Con \(u\le16\) la cota de pares viene de
\(3^u<2^{u+10}\). Al deshacer el último paso, ambos lados deben
usar la única preimagen impar y el precio se conserva. En dirección
contraria basta prolongar los dos recorridos.

Para las tres filas la menor divisibilidad después de N unos es
\(3^{N-1}\), la de L. Al añadir el siguiente uno ya se tiene \(3^N\).
Por eso un tope de \(Q(153)\) sirve para las tres desde N igual al
tope. [Conservación](CodexBCorteImpar.lean) ·
[Aplicación simultánea](CodexBTresPases.lean).

## 2. La parte finita del mapa F

El [precio de UltimoImpar](../../depuracion/fase4_20261218/lean/UltimoImpar.lean)
da para una primera llegada con p impares y a lo sumo s pares
\[
              3^{6p} U^6\le 2^{6(p+s)}(2p+1).
\]
Basta revisar \(1\le U<B\) si \(2^{6(q+s)}(2q+1)<3^{6q}B^6\).
La desigualdad persiste al aumentar q. El origen cero es fijo en F
y nunca llega a 1. Con \(B=2\) se obtiene 263 sin censo adicional.

* [CodexBPrimera.lean](CodexBPrimera.lean) prueba el paso general.
  [CodexBCota240.lean](CodexBCota240.lean) comprueba \(B=17500\)
  en 35 tramos. Se corta al llegar a 1, entrar en los ciclos de
  5 o 17 o gastar el presupuesto. Si se agotara el combustible de
  cálculo sin decidir, el validador devolvería falso.
* [CodexBExtremos.cpp](CodexBExtremos.cpp) examina cada arranque
  del 1 al 100000000 con s=153. El primer cálculo agrupa rachas
  mediante \(F^i(U)-1=(3/2)^i(U-1)\) en impares, y reutiliza los
  primeros descensos ya clasificados. El segundo aplica F un paso
  a la vez, aun en ciclos, hasta el primer 1 o el par 154. Se comparan
  los dos resultados en cada entero. [Registro](CodexBExtremos.txt).
* Para s=153 el máximo es 218 y **49577733** llega por primera
  vez al paso 371, tras 153 pares y 218 impares. El testigo se
  comprueba también en Lean. Para \(q=219\) basta \(B=85904192\).
  La [misma cuenta](CodexBExtremos.csv) determina los
  [154 máximos para s de 0 a 153](CodexBFronteras.csv). Para cada
  uno se comprueba que el B necesario queda dentro del censo.
  La columna `cantidad_de_maximos` cuenta los arranques del censo
  que alcanzan el máximo. Puede haber otros fuera del intervalo.

La cifra 219 es óptima para esta desigualdad sobre primeras llegadas
de F. Podrían bastar menos unos al imponer además la trayectoria
específica del origen y las otras visitas posibles.

## 3. El resto positivo tras la salida

Sea \(N=n+2\), \(j=J+2,\ w=W+1\). La reducción de dos bits de
[F4-268](../../depuracion/fase4_20261218/lean/DosBits.lean) deja
por descartar un pase a
\[
                 3^{n+g}(3v)+D,\quad 0\le D<3^g,
           \qquad\text{con peso } w+n+g\text{ y fecha }j+n.
\]
Si el visitante usa a lo sumo \(n+g\) impares ya lo excluye
[FrentePositivo.primer_caso](../../depuracion/fase4_20261218/lean/FrentePositivo.lean).
En los demás, conservar el factor 3 de \(3v\). Poner \(m=n+1=N-1\)
y cortar el sufijo más corto con \(m+g\) impares. Si su longitud
es E, el precio implica que toda la visita tiene a lo sumo \(153-g\)
pares. Luego \(E\le m+153\).

Restar \(2^E v\) al inicio del sufijo da un **impar positivo** y.
La cota estricta de FranjaPalabras permite la resta y la elevación
conserva las paridades. Quedan \(T^E y=D>0\), \(g\ge1\) y
\[
       3^{m+g}y\le2^E D<2^E3^g,\qquad
       y<2^{m+153}/3^m,\qquad w_{m+153}(y)\ge m+1 .
\]
Para \(m\ge q\) basta verificar \(w_{q+153}(y)\le q\) en los impares
\(y< B\), con \(2^{q+153}\le3^q B\). Al subir q en uno, la cota para
y disminuye y el peso sólo puede aumentar en uno.
[Argumento en Lean](CodexBFrente.lean).

q | B | Longitud | Máximo | Primer impar que lo alcanza | Consecuencia
---:|---:|---:|---:|---:|---
239 | 9371 | 392 | 210 | 6171 | [N=240 en Lean](CodexBPositiva.lean)
224 | 4103433 | 377 | 224 | 3732423 | [N=225 por recuento](CodexBPeso224.csv)
223 | 6155149 | 376 | 227 | 5649499 | [Falla la cota auxiliar](CodexBPeso223.csv)

[Dos recorridos](CodexBPesos.cpp) comparan peso y sitio final para
todos los positivos bajo B. Uno avanza paso a paso y el otro por
bloques de 13 bits con elevación. Para q=239 Lean prueba la cota
suficiente de 239 en impares, mientras el máximo exacto de 210
es [externo](CodexBPeso239.csv). Para q=223 el fallo en 5649499
está comprobado en Lean. Esto no implica un fallo del criterio
de salida para N=224.

## 4. Una consecuencia para visitantes físicos

**Demostrado en Lean**, [CodexBCinco.cinco](CodexBCinco.lean).
Si \(x\ge25993\) empieza con m impares, \(m\ge5\), \(0<y<x\)
y \(0\le d\le27\), entonces
\[
             T^{d+m}y=T^m x\quad\Longleftrightarrow\quad
             T^{d+5}y=T^5 x .
\]
Se aplica a los cinco padres 65535, 262143, 327679, 458751 y 524287
desde cero bits extra. El desplazamiento d de los relojes es fijo.
La restricción sobre d es esencial en la prueba. No se impone al H
del laboratorio.

Con k pares del visitante, [ColaDeCima.margen](../../depuracion/fase4_20261218/lean/ColaDeCima.lean)
da \(2^d3^k(x+1)\le3^d(y+2^k)\). Resulta \(k<d\). Si \(k\ge10\)
y \(d\le27\), sería \(2^{27}3^{10}(x+1)\le3^{27}(y+1024)\),
incompatible con \(y<x,\ x\ge25993\). Con k a lo sumo nueve el
visitante tiene más de m impares. La frontera \(Q(9)=6\) obliga a
deshacer el último impar de ambos mientras \(m\ge6\).

## 5. Cómo verificar

[Huella de los resultados](CodexBHuellas.txt) ·
[Revisión ligera](CodexBFronteras.py) · [Fuentes y axiomas](CodexBLean.txt).
En el HP, el primer comando revisa las tablas ya hechas. Añadiendo
`recalcular` tras la ruta nueva se repiten los dos censos por dos
métodos. El segundo comando compila en un directorio temporal
independiente y vuelve a comprobar los módulos con leanchecker.

```bash
c="$lab/codexB/CodexBImpares"
bash "$c/CodexBRepetir.sh" "$w/primeras"
bash "$c/CodexBFormal.sh" "$lab" ~/trabajoB/mathlib
```
