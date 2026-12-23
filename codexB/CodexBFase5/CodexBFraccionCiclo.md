# La fracción 4/3 y el primer ciclo

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Tiempo de reunión](CodexBMediaUniforme.md) · [GAO](CodexBGaoRectas.md)

**R37, demostrado en Lean.** Para cada x positivo y cada s positivo
comparar, fila por fila,
\[
                  x+3s n,\qquad x+4s n .
\]
Quitar los factores 2 de s y llamar d a su número. Existe un plazo
común para que las dos expresiones se encuentren en **todas** las
filas si y sólo si \(T^d x\) es 1 o 2. En T sirve el plazo \(d+2\).
También se puede usar el mapa clásico con un plazo posiblemente
distinto. Los dos viajeros pueden elegir fechas distintas en cada fila.

Por ejemplo, para \(x=5\) los pasos del atajo son
\(5\to8\to4\to2\to1\). El menor s que funciona es 8. Para ese s
\[
             T^3(5+24n)=2+9n=T^5(5+32n).
\]
Se puede sustituir 8 por cualquier múltiplo positivo. Para s igual a 4
puede haber reuniones individuales, pero ningún plazo finito las
abarca todas.

## De dónde sale la fracción

Sean H y w naturales, k impar. Las rectas
\[
        x+2^d3^w k n,\qquad x+2^{d+H} k n
\]
tienen la misma [forma reducida](CodexBPizarra.md) si y sólo si
\[
             T^H z=z,\qquad w_H(z)=w,\qquad z=T^d x .
\]
La primera coordenada obliga a volver a z. En la segunda se cancela
el mismo factor \(3^{w_d(x)}k\) de los dos lados. Para \(H=2,w=1\),
las ecuaciones pares e impares dan precisamente \(z=1\) o \(z=2\).
De ahí \(2^H/3^w=4/3\).

Incluso si se desconoce qué fracción buscar, hay dos rectas de pasos
positivos **distintos** que parten de x y se encuentran en todas las
filas con plazo común si y sólo si la órbita de x acaba repitiéndose.
Si sus pasos tienen la misma potencia de dos, al reducir se exigiría
que los pasos coincidiesen. Si son diferentes, las primeras coordenadas
reducidas proporcionan dos visitas al mismo sitio. La vuelta se construye
con cualquier ciclo efectivamente alcanzado.

[Fracción general, clasificación de los ciclos y caso 4/3](cruces/CodexBFraccionCiclo.lean).
El [empate en la primera fila](CodexBFormulaUniversal.md) pregunta
por un ciclo en el destino concreto z. Aquí se permite recorrer d
pasos desde x antes del retorno.

## Cuánto se puede pedir

Para la pareja de paso \(3s,4s\) son equivalentes

* \(T^d x\in\{1,2\}\).
* Las reuniones tienen un plazo uniforme.
* Se puede mantener acotado el [tiempo medio](CodexBMediaUniforme.md)
  en prefijos arbitrariamente largos para cada truncación.
* Con \(D=d+2+L\) y en un bloque de \(2^L\) índices consecutivos
  que empiece en \(M\ge6^D(x+1)\), se reúnen en D más de
  \(2^L-\binom L{\lfloor L/2\rfloor}\) parejas. Se puede fijar cualquier
  L y cualquier M en ese rango.

La última opción es sólo un equivalente finito. Comprobar
directamente \(T^d x\) es más barato. Con L igual a 10 el umbral
son 773 de 1024. Superarlo obliga a acertar en todas las filas.
[Criterios de media y de bloque](cruces/CodexBMediaPadres.lean).

**Qué queda abierto.** Para resolver Collatz falta obtener para
cada x algún s con una de estas propiedades. La proporción de
casillas con reunión tiende a uno al refinar, sea cual sea x
y sea cual sea s, por [GAO aplicado a ambas rectas](CodexBGaoRectas.md).
Esto incluye el caso hipotético de un x que nunca llegase a 1.

Raíz → padre \(P_r(t)=r+589824t\). Si \(x=P_r(t_0)\) y
\(s=589824\), los dos parámetros comparados son \(t_0+3n\) y
\(t_0+4n\). Representan subfamilias del mismo padre a 0 bits y
1 trito, y a 2 bits y 0 tritos, respectivamente. Aquí \(d=16\).
Se conserva el emparejamiento por n en ambas. Aumentar d permite
probar otras escalas, sin afirmar que una concreta cierre el padre.

