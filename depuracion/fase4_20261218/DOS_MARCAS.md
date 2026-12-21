# Dos marcas para reconocer el final de un recorrido

[Qué se consigue en enteros positivos](DENSIDADES_DE_PADRES.md) · [Continuaciones](CONTINUACIONES.md)

## Las siete notas señaladas por Omar

Las siete entregas de **lean_assurance_lab** en rStation estudian,
entre otros problemas, preparaciones diádicas para recorridos
**formales**. En la coordenada \(y=-x-1\) las ramas del atajo son
\((y-1)/2\) y \(3y/2\). Leer un cero y luego \(j\) unos tiene inversa
\(f_j(y)=1+2(2/3)^j y\). En un entero de Collatz cada rama viene
determinada por la paridad. En el problema formal se puede elegir.

* [390](https://rstation.ai/problems/collatz/papers/390) y
  [391](https://rstation.ai/problems/collatz/papers/391) ponen cotas
  al denominador de una entrada diádica en imágenes de \((1,3/2)\)
  para esperas \(t,t+1\). La segunda obtiene \(\ell<16M\) si
  \(t\ge10^5M,\ M=64\lceil(d+1)/t\rceil\) y el denominador reducido
  es \(2^d\).
* [394](https://rstation.ai/problems/collatz/papers/394) controla
  longitudes base excepcionales para una palabra fija.
  [397](https://rstation.ai/problems/collatz/papers/397) estudia
  el rango de los aproximantes y
  [404](https://rstation.ai/problems/collatz/papers/404) la pérdida
  de una dirección al evaluar en \(2/3\) bajo su hipótesis de
  entrada barata.
* [402](https://rstation.ai/problems/collatz/papers/402) relaciona
  la longitud con la cantidad de factores distintos. Su teorema 2
  usa como puntos de partida los once sitios de la órbita de
  \(-17\) en la coordenada trasladada. También allí las ramas
  posteriores se eligen libremente.
* [406](https://rstation.ai/problems/collatz/papers/406) muestra el
  riesgo de reemplazar las esperas por un control del error acumulado.
  Con esperas entre 1 y 23 admite un continuo de codificaciones con
  desviación acotada respecto de una plantilla de cincos y seises.

La pregunta útil para el laboratorio fue qué ocurre si se exige
**igualdad de llegada** y una entrada entera. Las dos marcas de esta
nota tienen longitudes muy diferentes. No usamos una cota de rango,
una aproximación real ni una clasificación de ciclos negativos.
Las conclusiones siguientes tampoco resuelven la pregunta general
de preparación diádica de esas entregas.

## F4-193. Reconocimiento de un sufijo arbitrario con dos esperas lineales

Para una palabra binaria \(v\) en orden cronológico, sea \(T_v\) la
composición formal de \(x/2\) y \((3x+1)/2\), \(w(v)\) el número
de unos y \(c(v)\) el de ceros. Definir
\[
 2^{|v|}T_v(x)=3^{w(v)}x+B(v),\qquad
 2^{|v|}(T_v(x)+1)=3^{w(v)}(x+1)+F(v).
\]
Entonces \(F(v)=B(v)+2^{|v|}-3^{w(v)}\). El aporte de cada cero
en posición \(i\), desde 0, es \(2^i3^{\#\text{unos posteriores}}\)
en \(F\). El de cada uno tiene la misma fórmula en \(B\).
En particular
\[
 F(vt)=3^{w(t)}F(v)+2^{|v|}F(t),\quad
 F(v)+3^{w(v)}\le 2^{c(v)}3^{w(v)},\quad F(v)<3^{|v|}.
\]
Para la cota se induce con \(F(1v)=2F(v)\) y
\(F(0v)=3^{w(v)}+2F(v)\). Dados el largo, el peso y \(F\),
la palabra queda determinada. La paridad de \(F\) indica el primer
bit y se reconstruye el resto por las mismas identidades.

**Lema.** Para cualquier palabra \(u\), incluso vacía, tomar
\[
 q=c(u)+2,\qquad A\ge12q,\qquad b\ge3c(u),\qquad
 M=0\,1^A\,0\,1^b u .
\]
Si \(v\) tiene el mismo largo que \(M\) y
\(T_v(z)=T_M(-1)\) para un **entero** \(z<0\), entonces las dos
palabras terminan en \(0\,1^b u\). La entrada de referencia \(-1\)
usa una rama formal inicial cero.

**Demostración.** Poner \(N=|M|\), \(a=-1-z\ge0\).
La igualdad es \(F(M)+3^{w(v)}a=F(v)\).
Como \(F(M)\ge3^{N-q}\), se obtiene
\(3^{c(v)}<2^{c(v)}3^q\), luego \(4c(v)\le11q\).
Aquí y más abajo se usa que \(3^n\le2^n3^r\) implica
\(4n\le11r\), pues \(3^7>2^{11}\).

Para toda palabra \(p\) existe una descomposición \(p=et\) con
\[
 F(t)<3^{w(t)},\qquad
 \max(F(p),3^{w(p)})\le 3^{w(t)}2^{w(e)}3^{c(e)}.
\]
Si \(F(p)<3^{w(p)}\), tomar \(e\) vacío. Si no, aplicar inducción
a la cola y reponer la primera letra delante de \(e\). Un uno
multiplica la cota de \(F\) por dos y un cero cuesta a lo sumo
tres veces el máximo anterior. En este caso el máximo nuevo es
\(F(p)\). Cancelando resulta \(4w(e)\le11c(e)\), en particular
\(|e|\le4c(e)\).

Aplicar esta descomposición **después de las primeras \(q\) letras**
de \(v\). Llamar \(r\) a esas letras seguidas de \(e\), de modo que
\(v=rt,\ |r|=d+1=q+|e|\). Entonces
\[
 d+3c(t)\le q+4c(v)-1\le12q-1\le A.
\]
Escribir \(M=(0\,1^d)s,\ s=1^L Y,\ L=A-d,\ Y=0\,1^b u\).
Se tiene \(|s|=|t|\) y \(2^L3^{c(t)}\le3^L\) por \(L\ge3c(t)\).
Así \(F(s)=2^L F(Y)<2^L3^{|Y|}\le3^{w(t)}\).

El aporte del prefijo de \(M\) al total es \(3^{N-q}\), múltiplo
de \(3^{w(t)}\), ya que se cortó después de al menos \(q\) letras.
También se anulan el aporte de \(r\) y el término con \(a\).
Se cancela **toda** la potencia \(2^{d+1}\) módulo \(3^{w(t)}\).
Los dos aportes finales están bajo el módulo, luego \(F(s)=F(t)\).
Esto evita exigir una racha común de largo creciente en cada corte.

Al restar las colas en la igualdad original queda
\(3^{d+w(s)}\le3^{w(t)}F(r)<3^{w(t)+d+1}\). Por tanto
\(w(t)\ge w(s)\). El primer cero de \(s\) y el de \(t\) están
en la misma posición, pues \(v_2(F(s))=L\).
Ahora \(F(Y)=3^{b+w(u)}+2^{b+1}F(u)<3^{b+w(u)+1}\)
por \(b\ge3c(u)\). Un solo uno más en la cola de \(t\) haría que
el aporte de su primer cero ya alcanzara la última potencia de tres.
Los pesos coinciden. La reconstrucción por paridad da \(s=t\).

## F4-194. Dos cotas de conteo según se pase o se evite el sufijo

Sea \(\beta=T_M(-1)\). Fijar enteros \(S\ge K>N\). Una palabra \(V\)
de largo \(S\), con \(K\) unos y primer bit 1, se admite si
\[
 B(V)\equiv 2^S\beta\pmod{3^K}.
\]
Es la condición para que
\(z=(2^S\beta-B(V))/3^K\) sea entero. El denominador de \(\beta\)
divide \(2^N\). Definir \(H=2^{S-N}F(M)=2^S(\beta+1)\).
Entonces \(3^K(z+1)+F(V)=H\).

* En total se admiten a lo sumo \(2^{S-K}\) palabras.
  Todos los \(F(V)\) tienen el mismo resto módulo \(3^K\) y están
  entre 0 y \((2^{S-K}-1)3^K\). Cada valor determina la palabra.
* Si se exige que \(V\) **no termine en \(u\)**, hay a lo sumo
  \(\lfloor H/3^K\rfloor\) palabras. En efecto, \(z\) es impar.
  Si fuera negativo, las primeras \(S-N\) ramas tendrían que ser
  las de su paridad y conservarían un entero negativo. Para un
  primer bit cero se fuerza que \(z+2\) sea par y para un uno que
  \(3(z+1)\) sea par, pues la parte restante tiene coeficiente
  impar y el numerador total es par. Se divide por dos y se repite.
  Aplicar F4-193 a las últimas \(N\) letras contradice la omisión.
  Así \(z>0,\ 3^Kz<H\). Para un mismo \(z\) sólo cabe una palabra.

En términos del mapa entre impares \(U(n)=(3n+1)/2^{v_2(3n+1)}\)
una palabra de \(K\) saltos de longitudes \(g_i\ge1\) da los bloques
\(1\,0^{g_i-1}\). Para saltos independientes de ley \(2^{-g_i}\)
la probabilidad de una palabra concreta es \(2^{-S}\). Sumando para
\(K\le S\le6K\), los dos límites de probabilidad son
\[
 (5K+1)2^{-K},\qquad (5K+1)(\beta+1)3^{-K}.
\]
A cada límite se añade a lo sumo \((3/(3/2)^6)^K\), por
\(\mathbb E(3/2)^{g_i}=3\). Se trata de la ley de los bits
independientes. El paso a enteros de un intervalo se explica en
[la aplicación](DENSIDADES_DE_PADRES.md).

## Alcance de la comprobación

En Lean están [las palabras](lean/PalabraTrasladada.lean),
[la segunda marca](lean/SegundoCero.lean), [el corte](lean/RachaDeCorte.lean),
[la separación](lean/SeparaCeros.lean), [el lema](lean/DosMarcas.lean),
[el signo](lean/SignoDeMarcas.lean) y [los dos conteos finitos](lean/CuentaDeMarcas.lean).
En el último se suministra la función de entradas enteras y la
descomposición en prefijo y cola. Las traducciones a congruencias,
probabilidades y densidades son escritas.
[Axiomas](evidencia/marcasAxiomas.txt) · [Enunciados](evidencia/marcasEnunciados.txt).

Para reproducir, usar [pruebasDiciembre.py](control/pruebasDiciembre.py)
como en [Iguales](IGUALES.md), con `--grupo marcas` y un destino nuevo.
[dosMarcas.py](control/dosMarcas.py) calcula \(F,B\) sumando las
contribuciones en sentido cronológico, contrasta los recorridos
enteros y prueba el corte por búsqueda del primer sufijo admisible.
[Control exacto](evidencia/marcas.csv) para todas las palabras de
0 a 16 bits y una elección de 373 bits en cada padre, con bordes
adicionales. Desde la carpeta de fase 4 se reproduce con
`python3 -B -I control/dosMarcas.py --padres ../zorro20261213/padres_tres_20261215.txt --bits 389 --largo 16`.
