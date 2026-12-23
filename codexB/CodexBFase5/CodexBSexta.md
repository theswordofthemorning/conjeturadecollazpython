# Cuánto se puede esperar al siguiente récord

[Inicio](README.md) · [Regla ejecutable de las dos cimas](CodexBDosCimas.md) · [Ley de las copias](CodexBPoda.md)

## Una cota de tiempo que depende solo del entero de partida

Parta de \(x>0\) y fije un entero \(C\ge1\). Escriba
\(n_j=T^j x\), \(w_j=\sum_{a<j}(n_a\bmod 2)\) y
\(\lambda_j=3^{w_j}/2^j\). Elija **cualquier** entero r tal que
\(r^5\ge Cx\). Se puede usar el menor posible.

**Demostrado en Lean.** Para decidir si alguna vez se da
\(\lambda_j>C\), basta recorrer las fechas \(0\le j\le 2Cxr\).
Si no se supera C, ya hay dos sitios iguales en ese tramo y la
pendiente nunca superará C. En una órbita que escape, para cada C
se debe superar el umbral dentro de ese plazo.
[PrimerRecord](lean/CodexBPrimerRecord.lean).

La cota vuelve a empezar cada vez que se reinicia el reloj desde otro
entero. No acota el número de reinicios. Tampoco identifica el ciclo
si se produce una repetición. C=1 es el caso usado para calcular
una flecha de \(L_*\).

## La desigualdad de sexta potencia

Si los impares anteriores a la fecha j son distintos y valen al menos
\(m\ge1\), se tiene
\[
  (6m-5)(2^j n_j)^6
       \le (6m-5+12w_j)(3^{w_j}x)^6 .
\]
Basta tomar \(m=1\) para una cota universal. Al conocer el menor
impar del tramo se puede conservar un factor más ajustado.

**Prueba.** El factor adicional a la pendiente, al pasar por un impar z,
es \(1+1/(3z)\). Defina \(B(z)=6z-5\).
Para cualquier positivo z,
\[
      B(z)(3z+1)^6\ \le\ (B(z)+12)(3z)^6 .
\]
Se comprueba al expandir. Si \(q=3z\), el lado derecho menos el
izquierdo es \(35q^4+70q^3+63q^2+28q+5\). Los coeficientes de grado
siete, seis y cinco se cancelan. Además \(B(z)+12=B(z+2)\).

Ordenando los \(w_j\) impares de menor a mayor, el de índice h
desde cero vale al menos \(m+2h\). La razón \(1+12/B(z)\)
disminuye al crecer z. Por eso el producto de las cotas de sexta
potencia es a lo sumo
\[
   \prod_{h=0}^{w_j-1}\frac{B(m+2h+2)}{B(m+2h)}
       =\frac{6m-5+12w_j}{6m-5}.
\]
La prueba formal trabaja en enteros, incluso al cancelar los factores.
[Desigualdad y producto](lean/CodexBSexta.lean),
[impares visitados](lean/CodexBImparesDistintos.lean) y
[cota final](lean/CodexBPrecioSexto.lean).

## Cómo obliga a un récord o una repetición

Si los sitios en las fechas 0 a N son distintos, el mayor es al menos
\(N+1\). Si también \(\lambda_j\le C\) en todo el tramo, aplicando
la cota de sexta potencia en la fecha del mayor,
\[
                 (N+1)^6\le (1+12N)(Cx)^6 .
\]
Para \(N=2Cxr\) esto es imposible porque
\(N^5\ge32(Cx)^6\) y \(32N>1+12N\).
[EsperaPrecio](lean/CodexBEsperaPrecio.lean).

¿Por qué la primera superación no puede ocurrir después de repetirse?
Porque sería un récord estricto de pendiente y, por tanto, un récord
estricto del valor de la órbita. Al repetirse un sitio se repite todo
su futuro. Aquel récord habría ocurrido antes.
[Comparación de récords](lean/CodexBRecordPrecio.lean).

El mecanismo también da una cuenta para cualquier prefijo aún
inyectivo. La razón \(n_j/(x\lambda_j)\) puede crecer a lo sumo como
\((1+12w_j/(6m-5))^{1/6}\). El [resultado de cola](lean/CodexBPrecioOrbita.lean)
da acotación uniforme de esa razón para una órbita inyectiva completa,
con una constante dependiente de la órbita. Este cálculo elemental
ofrece un plazo explícito para cada recorrido finito.

