# Después de las primeras K canciones

[Salón de Omar](SALON.md) · [Dos relojes en el piloto](SALON.html) · [Ritmo](RITMO.md)

En el ejemplo de las 2.472 cifras las dos ramas siguen separadas durante
decenas de miles de pasos. ¿Cuánto de ese tiempo están copiando a los
fantasmas? Para responder hay que fijar una longitud mínima. Con un solo
paso cualquier número imita a alguna fase. Con doce pasos el resultado
cambia mucho.

Se mantiene \(T(x)=x/2\) para pares y \((3x+1)/2\) para impares.
Una canción de índice \(i\) empieza en \(T^i x\). El corte inicial es
\(K=\lfloor\log_2 x\rfloor\). La barrera de esta nota es \(K^{30}\).
Se incluye la canción que lleva por primera vez por debajo de la barrera.

| Medición en el mismo piloto de 8.212 bits | A | B |
|---|---:|---:|
| Primer paso bajo la barrera | 37.897 | 37.462 |
| Entradas impares hasta ese paso | 18.975 | 18.701 |
| Mínimo de tramos de copia para cubrir todo | 9.380 | 9.205 |
| Copia más larga | 17 | 21 |
| Posiciones en copias de al menos 6 | 22.719 | 22.369 |
| Comienzos de copias de 12 | 124 | 162 |
| Posiciones distintas en copias de al menos 12 | 871 | 943 |

Es [medición de dos positivos](evidencia/umbral_salon.csv). En A, por
ejemplo, los 124 comienzos aportarían 1.488 posiciones si fueran
disjuntos. Los solapes dejan 871. Al contar cada mitad aparte también
se pierden las copias que cruzan la frontera. Aquí el corte K se usó
para elegir el ejemplo por su desnivel. Tampoco se supone que este
origen concreto esté fuera de los conjuntos excepcionales de las pruebas.

## La cuenta exacta de los solapes

En una palabra de \(2d-1\) paridades hay \(d\) posibles comienzos de
copias de \(d\) que cubren el centro. Una copia más larga que cubra
esa posición contiene una de longitud \(d\) que también la cubre.
Dar igual peso a todas las palabras equivale al período completo de
orígenes módulo \(2^{2d-1}\). Para \(d\ge6\) la fracción exacta de
centros cubiertos es

\[
 \nu_6=\frac{1221}{2048},\qquad \nu_7=\frac{3329}{8192},\qquad
 \nu_8=\frac{8117}{32768},\qquad
 \nu_d=\frac{15(d+1)}{2^{d+1}}-\frac{1056}{2^{2d}}\quad(d\ge9).
\]

Por ejemplo, \(\nu_{12}=12447/524288\), aproximadamente **2,374 %**.
La fracción de comienzos de longitud 12 es \(15/4096\).

**Descuento.** Si hay \(r>0\) comienzos acertados en orden, hay
\(r-1\) parejas consecutivas en esa lista. Se cuenta uno por acierto
y se resta uno por cada pareja de ese tipo. Si \(r=0\) ambas cuentas
valen cero. Para \(d\ge10\) se procede así.

1. Los dos aciertos consecutivos a distancia 1 equivalen a una copia de
   \(d+1\) pasos. Se descuenta \((d-1)15/2^{d+1}\).
2. Para una distancia \(j\ge2\), un solape de seis o más posiciones
   obliga a que las fases coincidan en el solape y da aciertos
   intermedios. Sólo queda \(v=d-j\) entre 1 y 5.
3. Escribir \(F(g)=-T(-g)\). Justo antes del solape las fases \(a,b\)
   deben tener distinta paridad y \(v_2(F(a)-F(b))=v\).
   La primera condición impide el comienzo en \(j-1\) y la segunda
   impide alargar la primera copia un paso más. Cualquier comienzo
   intermedio solaparía al menos seis posiciones con algún extremo.
   El número de pares ordenados de fases para cada \(v\) es
   \(C_v=24,14,8,6,2\). Cada par requiere \(d+j\) paridades y hay
   \(d-j=v\) posiciones para colocarlo. Por eso la segunda corrección
   es \(\sum_{v=1}^5 v C_v 2^v/2^{2d}=1056/2^{2d}\).

Se resta todo de \(15d/2^d\). Para \(6\le d\le9\) se cuenta el siguiente
acierto directamente desde los quince residuos posibles de la primera
copia. El caso 9 ya coincide con la fórmula.

- [HuecosFases](lean/HuecosFases.lean), [CrucesFases](lean/CrucesFases.lean),
  [TasaCruces](lean/TasaCruces.lean) y [UnionFases](lean/UnionFases.lean).
- [PromedioSolapes](lean/PromedioSolapes.lean), [CoberturaLarga](lean/CoberturaLarga.lean),
  [CrucesCortos](lean/CrucesCortos.lean), [CoberturaCorta](lean/CoberturaCorta.lean)
  y [BordesCopias](lean/BordesCopias.lean).

## Qué vale en una sola trayectoria

Fijar \(d\ge6\). Salvo un conjunto de positivos \(x\) de peso
\(\sum 1/x\) finito, se alcanza la barrera y se cumplen **a la vez**
las siguientes cotas en **toda** ventana \([a,a+n)\) con
\(T^i x\ge K^{30}\) para todo \(0\le i<a+n\). Definir
\(h=\lfloor\log_2 K\rfloor\), \(E=65536\sqrt{(h+1)n}\) y
\(\alpha=718234/2905901\).

| Medición dentro de la ventana | Centro | Error absoluto máximo |
|---|---:|---:|
| Impares | \(n/2\) | \(E\) |
| Tramos mínimos reiniciando al comienzo | \(\alpha n\) | \(E\) |
| Comienzos con d pasos completos de copia | \(15n/2^d\) | \(dE+d-1\) |
| Posiciones cubiertas sin duplicaciones | \(n\nu_d\) | \((2d-1)E+2(d-1)\) |

Además, cualquier copia ininterrumpida dentro de este recorrido mide a
lo sumo \(2^{38}(h+1)\). La prueba aplica la cuenta de tramos a la
ventana de la propia copia, en la que basta un tramo. El resultado
es asintótico. Las constantes superan el tamaño de la muestra de arriba.
Para ventanas con \(n/(h+1)\) tendiendo a infinito los errores relativos
tienden a cero. Se pueden elegir las ventanas después de mirar la órbita.

El control incluye al menos \(\lfloor4{,}81K\rfloor\) pasos.
Más generalmente, para cada \(\delta>0\) fijo, con sus propias
excepciones de peso finito, aún se está sobre la barrera en cada
fecha \(i\) con
\(i(\ln2-\tfrac12\ln3)\le(1-\delta)\ln x\).
Esto usa el plazo de primera entrada, sin presuponer que tras K pasos
lleguen bits aleatorios adicionales.

### Cómo pasar del período inicial al recorrido

Se guardan los instantes \(t\) en que \(149P_t-94t\) alcanza un
mínimo hasta ese momento, admitiendo empates. Aquí \(P_t\) es la
cantidad de impares hasta \(t\), con la entrada de índice \(t\)
excluida. En cada uno de esos instantes se reinicia la lectura en
\(z=T^t x\), que satisface \(z\le x+5000\).

- Una medida de error subaditiva, a lo sumo \(2n\), se prueba localmente
  en todas las ventanas de los primeros \(\lfloor\log_2 z\rfloor\)
  pasos. Para los tramos se añade uno al error en ventanas no vacías
  por el posible ahorro al pegar. Para las frecuencias se separan
  comienzos por su resto módulo la longitud de la palabra.
- Se cobra el coste de un fallo local sobre los **orígenes** que lo
  visitan mediante los recuentos inversos de [Ritmo](RITMO.md).
  En la banda \(4^s\le K<4^{s+1}\) el coste adicional de estos fallos
  es a lo sumo una constante por \(64^{-s}\). Las demás excepciones
  ya tienen peso finito en el control del ritmo.
- Para una ventana dada se toma el último mínimo registrado antes de
  empezar o al empezar. Si aún sobran muchos bits la ventana cabe en la
  lectura local. En caso contrario se corta en registros sucesivos y
  se suman los errores con la contracción de la altura binaria. Para
  ventanas cortas basta el límite \(2n\). Así el error final depende
  de la longitud de la ventana y del logaritmo de K.

La prueba usa [UltimoRecord](lean/UltimoRecord.lean),
[ReanudarLectura](lean/ReanudarLectura.lean),
[VentanaRecorrida](lean/VentanaRecorrida.lean),
[TarifaVentana](lean/TarifaVentana.lean),
[VentanasPagadas](lean/VentanasPagadas.lean) y
[EnsayoVentanas](lean/EnsayoVentanas.lean).
Las aplicaciones son [CamaleonasEnRuta](lean/CamaleonasEnRuta.lean),
[FrecuenciaEnRuta](lean/FrecuenciaEnRuta.lean),
[UnionEnRuta](lean/UnionEnRuta.lean) y [DespuesDelCorte](lean/DespuesDelCorte.lean).

## Lo que todavía puede ocurrir en el salón

[CierreSalon](lean/CierreSalon.lean) permite exigir este control en cada
rama de una lista afín finita, con la altura y el reloj de esa rama.
El criterio de retiro por la costura \(3j+2\) y su versión para todos
los positivos conservan la equivalencia. Las series para la fila 19,
la visita al piloto fijo y los vecinos literales conservan la divergencia
en sus respectivos enunciados. La propiedad de visitar un número
concreto depende de la parte de la órbita que ya pasó.

Una separación prolongada es compatible con cambios frecuentes de
disfraz. La cuestión que sigue abierta es cuándo las dos ramas visitan
un **mismo valor**, incluso con relojes distintos. Cada rama puede
cumplir por separado todas estas cuentas y el control acaba al caer
bajo su propia barrera.

## Control independiente

[Solapes](control/solapes.py) cuenta por sufijos de paridades las palabras
que evitan las quince copias y compara el complemento con la fórmula
para \(6\le d\le40\). Hasta \(d=9\) recorre además todos los orígenes
del período. [Tabla de valores](evidencia/solapes.csv).
En el piloto compara las coincidencias de palabras con la lectura
hacia atrás por fases y el coste óptimo por programación dinámica.

```bash
tmp=$(mktemp -d)
python3 -B -I control/solapes.py tabla --hasta 40 --directo 9 > "$tmp/solapes.csv"
python3 -B -I control/solapes.py ejemplo --bits 8192 --raiz 19 --limite 100000 > "$tmp/umbral_salon.csv"
cmp evidencia/solapes.csv "$tmp/solapes.csv"
cmp evidencia/umbral_salon.csv "$tmp/umbral_salon.csv"
```
