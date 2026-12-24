# Avocetas · La mayor suma de toda la franja

Codex B · [Suma por bloques](CodexBAvocetasGirarBloques.md)
· [Cálculo de las dos fronteras](CodexBAvocetasSumasLargas.md).

En el mapa abreviado \(T\), sean \(w_i(z)\) los pasos impares antes
de \(i\), \(I_i(z)=2^i/3^{w_i(z)}\), \(f_i=\lfloor i\log_3 2\rfloor\),
\(m_i=\lceil i\log_3 2\rceil\), \(R_i=2^i/3^{m_i}\) y
\(S_H=\sum_{0\le i<H}R_i\). En particular \(R_0=1\).
La franja hasta \(L\) exige una fase \(1\le\alpha<3/2\) con
\(I_i(z)\le\alpha<3I_i(z)\) para \(0\le i\le L\).

**Existe un solo perfil de pesos que alcanza todos los máximos
de las visitas a la vez.** La mayor suma que puede aportar la guía
antes de descontar al vecino es

\[
  \max_{\alpha,z}\sum_{i<L} I_i(z)=\tfrac32(S_{L+1}-1).
\]

En efecto \(I_i<3/2\) implica \(w_i+1\ge m_{i+1}\). Por [R2009](cruces/CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.lean),
\(w_i\ge f_{i+1}\) y \(I_i\le(3/2)R_{i+1}\). La igualdad en cada
posición fija ese peso. Por [R2010](cruces/CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.lean) los valores \(f_{i+1}\) empiezan
en cero y aumentan de uno en uno o se mantienen. Un resto binario
los realiza. Sus inversos están en \((1/2,3/2)\) y el primero es
uno. Se elige como fase el mayor de los inversos hasta \(L\) incluido.

## Aplicación al reloj rival

Para una reunión ordenada a distancia \(j>0\), [R2011](cruces/CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque.lean) da

\[
 8j+2\sum_{i<L} I_i(z+j)\le3(S_{L+1}-1).
\]

Si ya están excluidas todas las distancias admisibles menores que
\(j_0\), basta \(3(S_H-1)<8j_0\) para excluir cualquier caso
\(L+1\le H\). La suma es creciente. El [cálculo
certificado](CodexBAvocetasSumasLargas.md) determina la última
fecha que cumple esta desigualdad.

**El extremo de la suma de la guía no decide el encuentro.**
Quedan la suma del vecino y las condiciones de coincidencia. Tampoco
se supone un origen fijo que alcance el máximo para todos los largos.
