# Avocetas · Las columnas vuelven juntas con sus primeras fechas

Codex B · [Un examen por distancia](CodexBAvocetasUnaDistancia.md)
· [Trayectoria doble](CodexBAvocetasMatrizDeUnReloj.md)
· [Los dos mínimos para 4096 vecinos](CodexBAvocetasDosMinimos.md).

En el mapa abreviado \(T\), sea \(w_i(z)\) la cuenta de impares
antes de \(i\). Fijar \(J\ge1\), elegir \(b\) con \(3J\le2^b\)
y tomar \(K=18J(b+1)\). Usar orígenes \(z\ge0\) con fase
\(1\le\alpha<3/2\) y largo \(L\ge K\), es decir

\[
 2^i/3^{w_i(z)}\le\alpha<3\cdot 2^i/3^{w_i(z)}\qquad(0\le i\le L).
\]

Para cada \(1\le j\le J\) anotar la primera fecha \(k\le L\) en que
coinciden \(T^kz,T^k(z+j)\) y sus pesos, con
\(w_s(z)\le w_s(z+j)\) en todos los prefijos \(0\le s\le k\).
Si no la hay, anotar ausencia.

**Toda la lista se reproduce a la vez y con espera acotada.**
El tope de espera puede elegirse antes de elegir el origen, la fase
y el largo. También se conservan las ausencias. Intervienen todas
las distancias del bloque, incluso las que no admiten entrada impar.

## Por qué la lista deja de cambiar

1. [R1971](cruces/CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.lean) aplica [R1914](cruces/CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.lean) a la primera reunión de cada columna.
   Si la hay, se produce antes de \(K\).
2. [R1972](cruces/CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.lean) compara la respuesta para cada consulta hasta \(\min(i,L)\)
   con la misma consulta hasta \(\min(i,K)\). Una reunión persiste.
   Los \(K\) bits bajos bastan para la lista completa, por [R1961](cruces/CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.lean).
3. [R1973](cruces/CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope.lean) coloca cada resto posible en la tabla de semilargo \(K\).
   Hay a lo sumo \(K+1\) filas, contando las inactivas. Las listas
   activas persisten en todas las tablas mayores. El catálogo no
   gana otra lista a partir de \(K\).

## Dónde reaparece

Por [R1974](cruces/CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo.lean), cada fila activa vuelve en ambos sentidos con un plazo
común. Basta tomar un máximo finito de las esperas de [R1908](cruces/CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.lean) y [R1924](cruces/CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta.lean).
[R1975](cruces/CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas.lean) y [R1976](cruces/CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos.lean) obtienen un \(B>0\) que sirve para toda lista y todo
\(m\ge0\). Los índices se eligen antes que los nuevos orígenes.

* Hay un \(i\) en \([m,m+B)\) que copia la lista en la fila activa
  \(i\) de **toda** trayectoria doble de semilargo \(M\ge\max(K,m+B)\).
* Hay un \(i\) en ese mismo bloque, posiblemente distinto, que
  copia la lista desde \(T^i n\) en **toda** guía directa hasta
  \(i+M\), para todo \(M\ge K\).

El límite \(K\) admite mejoras por cualquier certificado que acote
las primeras fechas. **Queda abierta la dependencia de \(J\)**.
No se concluye que la lista completa para distancias ilimitadas
sea finita. La condición de orden de los pesos es importante aquí.
La prueba de existencia global de [R1957](cruces/CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.lean) puede omitirla sin que
se garantice la misma casilla.
