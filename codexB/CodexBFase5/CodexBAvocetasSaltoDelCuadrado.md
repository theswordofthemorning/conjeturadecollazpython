# Avocetas · Del cuadrado a un intervalo con plazos sin límite

Codex B · R1602–1607 · [Las dos preguntas](CodexBAvocetasPendientesDeLosDosRelojes.md)
· [El criterio de repetición](CodexBAvocetasInicios.md).

Para \(T(n)=n/2\) en los pares y \((3n+1)/2\) en los impares,
sean \(w_d(n)\) el número de impares entre las primeras \(d\)
entradas y \(\lambda_d(n)=3^{w_d(n)}/2^d\). Un origen **cruza**
antes de acabar \(H\) si alguna pendiente de fecha \(d\le H\)
es menor que uno. **Baja** si algún \(T^d n<n\) con \(d\le H\).
Ambos plazos empiezan en cero.

En cada rectángulo de presupuestos \((D,K)\) se pregunta si algún
socio menor encuentra a \(n\) en fechas \(d\le D,k\le K\) (`Dentro`).
La segunda pregunta admite cualquier socio con pendiente mayor, o
con pendiente igual y origen menor (`Gana`). Con \(K=0\) preguntan
exactamente por bajar y por cruzar, respectivamente ([R1602](cruces/CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.lean)).
Así que el acuerdo para todos los plazos incluye la igualdad de
las dos primeras fechas, permitiendo que ninguna exista.

* `Cuadrado H` pide el acuerdo para **todo \(n>1\)** y \(D,K\le H\).
* `Tramo L` lo pide para **todo \(1<n\le L\)** y ambos plazos
  arbitrariamente grandes.

## Pasar de una afirmación a la otra

Para \(H\ge2\), [R1607](cruces/CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.lean) da las dos implicaciones
\[
 \begin{aligned}
 \text{Cuadrado}(H) \ \land\
    (\forall\,0\le x\le L+\lfloor H/3\rfloor,\ x\text{ cruza hasta }H)
    &\ \Longrightarrow\ \text{Tramo}(L),\\
 \text{Tramo}(L)\ \land\ B_J\le L
    &\ \Longrightarrow\ \text{Cuadrado}(J).
 \end{aligned}
\]
Aquí \(B_J=\lfloor J\max(q_J,t_J)/3\rfloor\) es el
[borde de las pendientes](CodexBAvocetasPendientesDeLosDosRelojes.md).
La segunda implicación usa [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean) para los orígenes fuera del tramo.
La primera permite ganar mucho en los dos plazos a partir de un
mapa unidimensional. La franja adicional cubre incluso a un rival
que empiece por encima de \(n\).

1. Tomando el reloj del socio igual a cero, cada \(1<x\le L\)
   baja en \(H\) pasos o menos. Si \(D\ge H\) ambas respuestas
   son afirmativas con cualquier \(K\).
2. Para \(D\le H\), en un encuentro real mínimo el socio \(x<n\)
   no puede tardar más de \(H\). En efecto, si \(x>1\), en ese
   plazo vuelve a estar por debajo de \(n\). Si \(x=0,1\), en
   dos pasos está en su punto inicial. Desde ese nuevo socio se
   llegaría con menos pasos ([R1603](cruces/CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal.lean)).
3. Para `Gana` basta considerar el caso en que aún no se ganó
   dentro de \(D,\min(K,H)\). Tomada una fecha propia \(d\)
   ganadora, sus prefijos previos son firmes o ya se habría
   ganado con reloj rival cero. Por [R1379](cruces/CodexBAvocetasLosRivalesQuePuedenGanar.lean), cualquier socio que
   mejore la pendiente o empate tiene \(x\le n+\lfloor H/3\rfloor\).
   Elegimos el de menor tiempo para ese \(d\). Si tardase más de
   \(H\), al retirar su prefijo de pendiente menor que uno se
   obtendría una pendiente estrictamente mejor para el mismo
   destino. Eso contradice el tiempo mínimo ([R1604](cruces/CodexBAvocetasQuitarElPrefijoQuePierdePendiente.lean) y [R1605](cruces/CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente.lean)).
4. Los dos recortes dejan el problema dentro del cuadrado.
   [R1606](cruces/CodexBAvocetasDelCuadradoALosDosRelojesSinLimite.lean) concluye el acuerdo sin límite de tiempo.

La prueba es condicional a los cruces del intervalo indicado.
Pedirlos a todas las escalas sin demostrar una cota uniforme en
cada tramo trasladaría aquí la dificultad de excluir una fuga.
El resultado por sí solo tampoco fuerza un primer cruce para
cada origen positivo mayor que uno.
