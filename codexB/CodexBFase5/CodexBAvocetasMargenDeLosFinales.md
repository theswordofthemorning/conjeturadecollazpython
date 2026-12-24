# Avocetas · Cuántos bits libres necesita un final arbitrariamente largo

Codex B · R1783–1787 · [Finales prescritos](CodexBAvocetasFinalPrescrito.md)
· [Tablas](CodexBAvocetasTablasDeFinales.md).

Fijar la pérdida permitida \(\omega\ge0\) en unidades del origen.
Sirve cualquier entero \(B\ge0\) con
\[
              18\omega+m_B\le 2B+2.
\]
En particular basta \(B\ge18\omega-2\) pues \(m_B\le B\).
El mismo \(B\) sirve para **todos los largos de final \(h\ge2\)**.
En la [prueba anterior](CodexBAvocetasTablasDeFinales.md) se podía
tomar \(B=2(h-1)\) para cualquier pérdida. Ahora se puede elegir
el que más convenga de los dos criterios.

| Pérdida máxima | \(B\) suficiente |
|---:|---:|
| \(1/9\) | 0 |
| \(1/8\) | 1 |
| \(2/9\) | 2 |
| \(1/3\) | 3 |
| \(1/2\) | 6 |
| \(1\) | 12 |

Para \(i=r+B\) pasos libres antes del final, si algún comienzo
sirve, uno con la guía en las primeras \(r\) posiciones también
sirve. Sólo queda elegir los \(B\) bits siguientes antes de
escribir los \(h\) del final.

## Cómo se recupera la guía

Tomar una palabra de \(N+2\) pasos del atajo con todos los
prefijos anteriores firmes y pérdida a lo sumo \(\omega\).
Sea \(r+B\le N\). Tiene que haber un \(p\) entre \(r\) y \(r+B\)
inclusive con \(w_p=m_p\). Si no, el gasto hasta \(r\) es al
menos dos por haber abierto un exceso. Desde entonces cada paso
de la guía que avanza cuesta uno y cada pausa dos. Así [R1783](cruces/CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.lean) da
\[
 V_N\ge2+2B-(m_{r+B}-m_r)\ge 2+2B-m_B.
\]
Por [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean) todo gasto positivo es estrictamente menor que
\(18\omega\). Esto prueba la existencia del empate en [R1784](cruces/CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.lean),
sin hipótesis sobre ciclos.

Se reemplaza el principio hasta \(p\) por la guía y se deja
igual el resto de la palabra. [R1785](cruces/CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate.lean) comprueba que desde \(p\)
los pesos de prefijo no cambian. El nuevo sumando menos el
anterior es no negativo e idéntico para **todos** los plazos
desde \(p\). [R1786](cruces/CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes.lean) permite elegir antes un horizonte finito
cualquiera que incluya la prueba. Ese mismo reemplazo conserva
todos los finales que empiecen a partir de \(r+B\) hasta el
horizonte y todas las cotas de pérdida que ya se cumplían
en las fechas correspondientes.

[R1787](cruces/CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.lean) vuelve a obtener así la lectura por intervalos de fase.
Las dos condiciones de \(B\) son suficientes. No se ha exigido
que \(B\) sea el menor posible.
