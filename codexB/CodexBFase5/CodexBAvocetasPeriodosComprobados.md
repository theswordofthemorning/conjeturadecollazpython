# Avocetas · Una excepción repetida para 301 993 plazos

Codex B · R1416–1417 · [Dos bordes](CodexBAvocetasPeriodoDelSocio.md)
· [Dos fracciones](CodexBAvocetasDosFracciones.md)
· [Resultados](evidencia/CodexBAvocetasPeriodo36.txt).

Usamos \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares. Para un
positivo \(n\) se pregunta si existe \(0<x<n\) que llegue a
\(T^d n\) en alguna fecha \(0\le k\le d\). Es la negación de
\(V_d(n)\) en la [nota del período](CodexBAvocetasPeriodoDelSocio.md).

## Resultado

* Para cada \(1\le d\le301\,993\), la respuesta es la misma en
  \(n\) y en \(n+2^d\) **para todo \(n>1\)**. También vale al
  añadir cualquier múltiplo positivo de \(2^d\).
* Para cada \(2\le d\le301\,993\), \(n=1\) es la única excepción.
  El 1 carece de socio menor. La primera copia \(1+2^d\) sí lo tiene.
  Para \(d=1\) tampoco hay excepción en 1.
* En el [problema de los vecinos](CodexBAvocetasBordeAritmetico.md),
  desde el piso 81 hasta el 301 992 inclusive no hay preguntas.
  En los anteriores quedaron 13 y se verificaron las 13 reuniones.

Hay infinitos orígenes incluidos en cada plazo. **El número de
plazos es finito.** Para un \(n\) dado se sigue necesitando algún
plazo en que aparezca su socio menor.

## Alcance de la prueba y del cálculo

[R1416](cruces/CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno.lean) certifica la coincidencia entre \(V_{81}\) y la elección por
encima de uno. Cabe en el núcleo de Lean. El margen vale 2349 y
todos los enteros de 2 a 2349 descienden en el plazo. Un elegido
no desciende por la fórmula afín y la firmeza, y el descenso
excluye también \(V_{81}\).

Para los plazos hasta 81 se hizo asimismo el
[control directo](control/CodexBAvocetasPeriodoDelSocio.py) de
los dos criterios dentro del margen de cada piso. Se examinaron
80 605 parejas de fecha y origen. Las 80 diferencias se producen
sólo en 1, una por plazo a partir de 2. Para los demás orígenes
se aplica [R1405](cruces/CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.lean).

[R1417](cruces/CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno.lean) prueba en Lean cómo continuar para todos los plazos \(d\)
que satisfagan
\[
  L_{j+1}<m_j\qquad(81\le j<d).
\]
Los siguientes **datos de entrada son externos a Lean**.

1. Se usan los [mínimos del árbol](CodexBAvocetasFranja.md) hasta
   376. A partir de entonces \(m_j>2^{26}\).
2. Un [segundo mapa](evidencia/CodexBAvocetasFirmes36.csv) determina
   que ningún entero de 1 a \(2^{36}\) es firme en todos los prefijos
   hasta 552. Luego \(m_{552}>2^{36}\). A partir de 552 sigue siendo
   válida la misma cota inferior.
3. Con estas cotas, el control de los dos bordes comprueba las
   desigualdades mediante potencias consecutivas en la parte inicial
   y con [cuatro enteros](CodexBAvocetasDosFracciones.md) para los
   intervalos restantes. Ambas lecturas se cruzan hasta la altura
   25 000.

El primer borde que supera la última garantía se presenta en la fecha
301 994. La pareja que lo certifica es \(190537/301994,\ 111202/176251\).
Entonces \(q=15\,502\,073,\ t=277\,761\) y
\(B_{301994}=1\,560\,511\,011\,187\). Es el límite de este mapa.
No demuestra que aparezca una excepción allí.

## Cómo se comprueba la firmeza

Un origen es firme hasta \(d\) si todo prefijo \(j\le d\) tiene
\(3^{w_j}\ge2^j\). Aquí \(w_j\) cuenta los impares antes de la
fecha \(j\). Los elegidos cumplen esta condición ([R1334](cruces/CodexBAvocetasTodoPrefijoDeUnRecord.lean)).
Los dos programas prueban los positivos menores que \(2^D\) y
\(2^D\) falla por paridad en el primer paso.

* [Por restos](control/CodexBAvocetasFirmesPorBloques.cpp) se generan
  los prefijos firmes hasta \(h=D-12\) con el árbol binario. En cada
  uno se completa \(n=i+2^h b\) con \(0\le b<4096\). Como
  \(T^h n=T^h i+3^{w_h}b\), cada resto de la salida módulo 4096
  ocurre exactamente una vez. Basta invertir los restos que sobreviven
  al bloque. Cada bloque de doce pasos aplica la identidad afín
  para ese resto y comprueba sus doce prefijos.
* [Por saldo](control/CodexBAvocetasFirmesPorSaldo.cpp) se recorren
  en orden natural el prefijo hasta \(D-24\) y dos bloques binarios
  de doce bits. Se comprueba el saldo \(1054w_j-665j\) sin invertir
  restos. El [control en Python](control/CodexBAvocetasFirmesPorBloques.py)
  certifica con potencias enteras que para todas las fechas usadas
  la condición de saldo no negativo equivale a la de firmeza.
  El uso de la fracción \(665/1054\) está limitado a esas fechas.

Se cotejó el mapa entero en \(D=26,32,36\). En el último caso hay
527 682 754 prefijos firmes de largo 36, cantidad contrastada por
una recurrencia binomial. Se conservan cinco orígenes a 540 pasos
y ninguno a 552. En los bloques se usa aritmética de hasta 128 bits
con límites en los parámetros y comprobación de exceso.

## Reproducción del mapa de 36 bits

Desde la carpeta de la fase, con C++17 y Python 3.

```sh
zona=$(mktemp -d)
mkdir "$zona/a" "$zona/b"
f=control/CodexBAvocetasFirmesPorBloques
g=control/CodexBAvocetasFirmesPorSaldo
g++ -O3 -std=c++17 "$f.cpp" -o "$zona/restos"
g++ -O3 -std=c++17 "$g.cpp" -o "$zona/saldo"
python3 -I -B "$f.py" --bits 36 --bloques 64 --umbrales > "$zona/u"
"$zona/restos" 36 12 64 "$zona/u" > "$zona/a/0.csv"
"$zona/saldo" 36 64 > "$zona/b/0.csv"
python3 -I -B "$f.py" --bits 36 --bloques 64 --carpeta "$zona/a" \
    --contraste "$zona/b" > "$zona/f36.csv"
cmp "$zona/f36.csv" evidencia/CodexBAvocetasFirmes36.csv
python3 -I -B control/CodexBAvocetasPeriodoDelSocio.py \
    --tabla evidencia/CodexBAvocetasPrimerIndice.csv --limite 67108864 \
    --ampliar "$zona/f36.csv" > "$zona/p36.txt"
cmp "$zona/p36.txt" evidencia/CodexBAvocetasPeriodo36.txt
```
