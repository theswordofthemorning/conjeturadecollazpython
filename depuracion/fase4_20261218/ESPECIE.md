# Qué se conserva al cambiar de mapa

[F4-06 a F4-09](tandas.json) · [Piloto](PILOTO.md#5-especie) · [Lean](lean/EntreMapas.lean)

En los mapas de la ficha la operación par es dividir por dos y la impar
es \((ax+e)/2\). Sólo se comparan orígenes positivos, sin detenerse en
1. El peso \(w\) de \(k\) pasos cuenta las entradas impares.

## Dos incompatibilidades

Para \(3x+1\), multiplicar las desigualdades de cada paso o inducir da
\[
3^w x+w\ \leq\ 2^k T^k x\ \leq\ 4^w x .
\]
En la izquierda cada unidad añadida en un impar contribuye al menos
uno al numerador final. En la derecha se usa \(3y+1\le4y\) para
\(y\ge1\).

* Si el recorrido de \(5x+1\) no termina más arriba, entonces
  \(5^w<2^k\) para \(k>0\). La desigualdad es estricta por las
  unidades añadidas si \(w>0\), y por \(2^k>1\) en otro caso.
  Todo origen de \(3x+1\) con esos \(k,w\) baja.
* Si el de \(3x-1\) no termina más abajo, \(2^k\le3^w\) y
  \(w>0\). Todo origen de \(3x+1\) con esos \(k,w\) sube.

[Lean](evidencia/axiomas.txt) comprueba las dos implicaciones incluso
si los impares están en otro orden. Para una vuelta propia queda
\(3^w<2^k\le4^w\). La vuelta del 1 satisface la igualdad derecha.

## La palabra exacta

Para una palabra de paridades, sea \(A\) la constante de la composición
formal de \(3x+1\). Se comienza en cero y al leer un impar en la posición
\(i\), numerada desde cero, se sustituye \(A\) por \(3A+2^i\).
Un par la deja intacta. La única raíz periódica para esa palabra es
\[
q=\frac{A}{2^k-3^w}.
\]
La palabra con sólo pares da cero. En las restantes, la raíz es un
entero positivo exactamente cuando el denominador es positivo y divide
a \(A\). En efecto, la igualdad final impone al reducir módulo dos la
paridad del primer paso. Tras consumirlo se repite el argumento con la
palabra restante y el destino entero. Una repetición de una vuelta más
corta también cuenta como retorno.

En forma reducida \(q=x/d\), con \(x>0\) y el signo en \(d\), se tiene
\(\gcd(d,6)=1\). El mismo argumento de integridad vale para
\(3x+d\), pues \(d\) es impar y la vuelta exige
\(2^k x=3^w x+dA\). Como multiplicar por 3 o dividir por 2 conserva
la coprimalidad con \(d\), en cada rotación el denominador firmado
reducido sigue siendo \(d\). Se ha descrito una vuelta entera en un mapa
con otro término independiente.

La palabra 1110000 del 13 impone \(d=101\), con numeradores
\(19,79,169,304,152,76,38\). Aunque la cuarta fracción es mayor que
uno, la rotación conserva la falta de integridad. La palabra 110 del 5
impone \(d=-1\). Para nuestro mapa hace falta **\(d=+1\)**.

La prueba del denominador es escrita. [Hasta 14](evidencia/09.txt)
se revisaron todas las rotaciones. [Hasta 22](evidencia/07.csv) se
examinaron 8388584 palabras con algún impar. Los controles son finitos.
El criterio aún admite investigar otras palabras de \(3x+1\).
