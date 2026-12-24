# Avocetas · Varios cambios independientes de la palabra máxima

Codex B · R1719–1723 · [Un solo cambio](CodexBAvocetasOctavo.md)
· [Grado de la cuenta](CodexBAvocetasGrado.md)
· [Censo](evidencia/CodexBAvocetasGrado.csv).

Para \(h=d+2\) pasos del atajo tomamos la palabra de [coste máximo](CodexBAvocetasCosteExtremo.md).
Tiene \(w_i=m_i=\lceil i\log_3 2\rceil\) hasta \(d+1\) y termina
con un paso impar. En una pausa \(t<d\) se tiene \(m_{t+1}=m_t\).
Como no hay pausas contiguas, los dos dígitos de paridad en
\(t,t+1\) son siempre 01.

Se puede elegir **cualquier subconjunto** \(S\) de esas pausas
y pasar simultáneamente sus pares 01 a 10. Los prefijos siguen
firmes. Se conserva el peso total y la pérdida exacta es
\[
 M_h-S_h(y)=\sum_{t\in S}\frac{R_t}{3},\qquad
 R_t=\frac{2^t}{3^{m_t}}.
\]
La independencia se refiere exclusivamente a poder hacer los
cambios a la vez y sumar sus costes.

* En [R1719](cruces/CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores.lean) el peso tras \(i\) pasos, para \(1\le i\le d+1\),
  es \(m_i+\mathbf1_{i-1\in S}\). Desde \(i=0\) hasta el final
  cada incremento vale cero o uno.
* [R1720](cruces/CodexBAvocetasDosListasDeCambiosDanRestosDistintos.lean) construye un resto \(y\bmod 2^h\) con esos pesos por
  [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean). Se recupera todo \(S\) leyendo los pesos, de modo que
  dos elecciones distintas nunca se confunden.
* [R1721](cruces/CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios.lean) aplica la identidad de [R1637](cruces/CodexBAvocetasLaPerdidaExactaDeUnCambio.lean) para cuatro veces la pérdida.
  Sólo cambian los inversos tras \(t+1\) pasos para \(t\in S\),
  cada uno en \(4R_t/3\). El inverso al final queda igual.

## Cuántos lugares útiles se garantizan

Para \(1/3<\beta\le1/2\) racional, cada \(R_t\le\beta\) da una
pausa y cuesta a lo sumo \(\beta/3\), por [R1722](cruces/CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.lean). Sea \(B\) el
[plazo mínimo](CodexBAvocetasTechoDelRetorno.md) de \((1/3,\beta]\).
Cada bloque completo de \(B\) índices entre 0 y \(d-1\) da un
lugar diferente, por [R1723](cruces/CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta.lean). Esto permite elegir \(s\) cambios
de al menos \(\binom{\lfloor d/B\rfloor}{s}\) maneras. Se usa la
convención de valor cero si no hay \(s\) lugares.
