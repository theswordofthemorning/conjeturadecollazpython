# Avocetas · Dos conjuntos describen cada excepción

Codex B · R1663–1670 · [Coste máximo](CodexBAvocetasCosteExtremo.md)
· [Cuenta literal](evidencia/CodexBAvocetasCodigos.csv)
· [Aplicación a los dos relojes](CodexBAvocetasVentanasConExcepciones.md).

Sean \(x,y\) dos palabras de paridad de \(d\) pasos del atajo \(T\).
Escribimos primero la paridad del origen y usamos índices desde cero.
La primera palabra sirve de guía. El saldo tras \(i\) pasos es
\(e_i=w_i(y)-w_i(x)\), donde \(w_i\) cuenta los unos de las primeras
\(i\) posiciones. Se admiten todas las palabras con saldos no negativos.
Cada palabra corresponde a un único resto módulo \(2^d\), por [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean).

En una posición \(i\) se paga cero cuando \(e_{i+1}=0\).
Si \(e_{i+1}>0\), se paga uno cuando la guía lleva un uno y dos
cuando lleva un cero. Se llama \(V\) al gasto y \(P\) al número
de ceros de la guía. **Con \(V\le K\) hay a lo sumo**
\[
 C(P,K)=\sum_{s=0}^{\lfloor K/2\rfloor}
 \binom Ps\binom{K-s}s
\]
palabras admitidas por guía. Para gasto fijo el grado de la cota
en \(P\) es \(\lfloor K/2\rfloor\).

## Dónde se abre y dónde se cierra

* \(A\) guarda las posiciones donde la guía tiene cero y la otra
  palabra uno. Cada una abre una unidad de saldo.
* Un avance de la guía con saldo **anterior** positivo recibe un
  número, por orden y desde cero. Sólo se numeran esos avances.
  Si la otra palabra tiene cero, se cierra una unidad. Guardamos en
  \(B\) el número de ese avance, en lugar de su posición original.
* Si hubo \(r\) avances numerados, se añaden a \(B\) los números
  \(r,\ldots,r+e_d-1\) por el saldo que quedó abierto.

Por ejemplo, con la guía `01101` y la palabra `11011` los saldos
tras los pasos son \(1,1,0,1,1\). Se abren las posiciones
\(A=\{0,3\}\). Los avances numerados se dan en \(1,2,4\).
El segundo cierra una unidad. El saldo final es uno, por lo que
\(B=\{1,3\}\). El gasto es \(2+1+0+2+1=6\).

[R1663](cruces/CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.lean) y [R1664](cruces/CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.lean) prueban que \(|A|=s\) es el número de cierres
más el saldo final y que \(s+r+e_d\le V\). Por tanto \(2s\le K\).
[R1665](cruces/CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.lean) coloca los \(s\) elementos de \(B\) en \([0,K-s)\).
En cada cero de la guía basta leer \(A\). En cada uno con saldo
nulo el otro uno es forzoso. Si hay saldo, se consulta en \(B\)
el número del avance. [R1666](cruces/CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto.lean) reconstruye así la palabra y [R1667](cruces/CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.lean)
cuenta las parejas de conjuntos. Algunas parejas nunca se usan.

## De las fichas a la distancia al máximo

Para \(h=d+2\) se toman los \(d\) primeros pasos de una
[palabra extrema](CodexBAvocetasCosteExtremo.md) como guía.
Sus pesos son \(m_i=\lceil i\log_3 2\rceil\).
La palabra examinada debe ser firme en todo prefijo \(i<h\).
En cada fecha con exceso la diferencia entre el inverso máximo
\(2^i/3^{m_i}\) y el real \(2^i/3^{w_i}\) supera \(2/9\).
Tras un cero de la guía el primer inverso supera \(2/3\), por lo
que la diferencia supera \(4/9\). Esto paga las dos fichas.

[R1668](cruces/CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.lean) y [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean) usan el desglose de [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean) y obtienen
\(V\le18(M_h-S_h(y))\), con desigualdad estricta si \(V>0\).
El máximo \(M_h\) y el coste \(S_h\) se miden en unidades de
entrada. Los dos últimos pasos quedan libres para esta cota.
[R1670](cruces/CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.lean) demuestra que el número de clases módulo \(2^h\) con
\[
 18(M_h-S_h(y))\le K+1
\]
es a lo sumo \(4C(d-m_d,K)\). El extremo derecho está incluido.
Así se controla cualquier franja de anchura fija, incluidas las
que permiten muchas excepciones simultáneas.

El [control independiente](control/CodexBAvocetasCodigos.py)
lee todas las parejas de restos binarios hasta longitud nueve.
Reconstruye la palabra desde los conjuntos y compara la distribución
del gasto con otra cuenta por saldo. A nueve pasos hay 92 378 parejas
admitidas entre 262 144. El total también se comprueba por reflexión.
A saldo final \(e\ge0\), de las \(\binom{2d}{d+e}\) parejas se
excluyen \(\binom{2d}{d+e+2}\) intercambiando las dos palabras
hasta el primer saldo negativo. Al sumar queda \(\binom{2d+1}d\).
