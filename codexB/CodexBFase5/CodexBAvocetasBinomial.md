# Avocetas · El mismo coeficiente para las tres listas

Codex B · R1314–1322 · [Coste de acortar](CodexBAvocetasCoste.md)
· [Notación de los récords](CodexBAvocetasRecords.md).

Sea \(k_d=\min\{w:2^d\le3^w\}\) y \(C_d=\binom d{k_d}\).
Para el atajo \(T\) de las notas enlazadas, contamos hasta la altura
\(d\) las firmas distintas de peso positivo. \(Q_d\) cuenta la lista
original, \(N_d\) la reducida y \(R_d\) sus récords. Para \(d\ge4\),
\[
 \boxed{\quad\frac{C_d}{2^{25}(d+1)^{50}}\le R_d
              \le N_d\le Q_d\le45 C_d\quad}
\]
[R1322](cruces/CodexBAvocetasDosCotasAlrededorDelMismoBinomial.lean) certifica las cuatro desigualdades sin divisiones. El factor
polinómico es deliberadamente conservador. Es útil para el exponente
asintótico. Para tableros pequeños interesa más
[la cota elemental](CodexBAvocetasRecords.md).

## Bajar el coste a la misma altura

Por [R1314](cruces/CodexBAvocetasMargenLogaritmicoParaLosRecords.lean) tomamos \(g=\lfloor\log_2(2(d+1)^4)\rfloor+1,\ L=3g\).
Entonces \(2(d+1)^4 3^L\le4^L\) por \(2\cdot27\le64\).
[R1315](cruces/CodexBAvocetasElPrimerPesoQueCompensaLaAltura.lean) da
\[
 5d/8\le k_d\le(2d+2)/3,\qquad k_{d+1}-k_d\in\{0,1\}.
\]
Según cambie o no el peso, la razón \(C_{d+1}/C_d\) es
\((d+1)/(k_d+1)\) o \((d+1)/(d+1-k_d)\). Ambas están entre uno
y tres ([R1316](cruces/CodexBAvocetasElCambioDeUnPisoAlSiguiente.lean)).

Con \(m=\max(0,d-2L)\), resulta \(C_d\le3^{2L}C_m\).
Para \(m>0\), [R1313](CodexBAvocetasCoste.md) da
\(C_m\le2(d+1)^2R_d\). Si \(m=0\) basta \(R_d\ge1\).
Además \(3^{2L}=3^{6g}\le2^{12g}\le(4(d+1)^4)^{12}\).
El producto de las cotas da la primera desigualdad ([R1317](cruces/CodexBAvocetasSinMargenDeAltura.lean)).

## Contar todas las originales desde arriba

En el piso \(m\), cada pregunta tiene al menos un índice de peso \(w\)
con \(2^m<4\cdot3^w\), luego \(w+2\ge k_m\). Hasta dos pesos por
debajo del crítico, el binomial vale como máximo \(4C_m\) y \(2C_m\),
respectivamente. Se usa el cociente de dos binomiales consecutivos y
\(3k_m\le2m+2\) ([R1318](cruces/CodexBAvocetasLosDosPesosAnteriores.lean)). Desde \(k_m\) el cociente al aumentar
el peso es a lo sumo \(2/3\), por \(5m\le8k_m\). La cola completa es
a lo sumo \(3C_m\) ([R1319](cruces/CodexBAvocetasLaColaDeLosPesosAltos.lean)). Con \(\binom mw\) índices de cada peso
se obtienen a lo sumo \(9C_m\) preguntas nuevas ([R1320](cruces/CodexBAvocetasNueveVecesElCoeficiente.lean)).

Para \(m\ge4\) se verifica \(5C_m\le4C_{m+1}\) volviendo a los dos
cocientes de [R1316](cruces/CodexBAvocetasElCambioDeUnPisoAlSiguiente.lean). Hasta el cuarto piso basta la monotonía. Así
\(\sum_{m=0}^d C_m\le5C_d\) por inducción ([R1321](cruces/CodexBAvocetasSumaDeLosCoeficientesCriticos.lean)). Multiplicar por
nueve concluye.

Una reducción que todavía conserve todos estos récords puede ahorrar
como máximo un factor polinómico frente al recuento original. El
resultado trata el tamaño de las listas. Una demostración por familias
puede evitar enumerarlas.
