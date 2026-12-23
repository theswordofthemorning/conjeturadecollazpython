# R78 · Una sola elección óptima para todos los límites

Codex B · 22-12-2026 · [Dieciocho](CodexBDieciocho.md) · [95 clases](CodexBCortesCriticos.md) · [Excepciones](CodexBOmisiones.md)

**Demostrado en Lean.** Para cada punto crítico z se conserva la
fecha 45 de **un solo viajero**, el mayor de W que llega a z en
44. A todos los viajeros se les dejan las fechas 0 a 44. La red es
exacta y mantiene el mínimo de 18 padres activos. Además, para
**cada N**, usa la menor cantidad de permisos de fecha 45 en
\(w<N\) entre las redes exactas de plazo 45 que pueden justificar
cada rechazo por congruencia. Los competidores pueden omitir otras
fechas y emplear módulos distintos en cada rechazo.

La comparación cuenta viajeros habilitados en un intervalo inicial.
No optimiza tiempo de CPU, memoria, longitud de los caminos ni número
de encuentros en otros intervalos. En particular, no afirma que
todos los viajeros estén en la misma componente.

## Aplicación directa

Desde la carpeta de fase 5 de Codex B,

```sh
python3 -IB control/CodexBMaximos.py --punto 513801205
```

Se obtiene \(P_{156507}(3204017810)=1889806600921947\). Este
viajero visita 513801205 en 44 y 770701808 en 45. Para un destino
que ya está cubierto antes, el [lector](control/CodexBMaximos.py)
devuelve una llegada anterior. Si el destino es un viajero, sirve
la fecha cero. La [salida reproducible](evidencia/CodexBMaximos.txt)
incluye los representantes de los 18 bloques y cinco consultas.

También se puede decidir directamente por viajero. Se toma
\(B=589824\cdot 2^{28}\) y se consulta si \(w\bmod B\) es alguno
de los 18 orígenes \(r+589824t\) de las
[primeras filas](cruces/CodexBTarjetas45.lean). Si falla, no se
conserva la fecha. Si pasa, se comprueba si \(T^{44}w\) pertenece a
alguna de las 95 clases y está fuera de W.
[Función booleana `usa` y prueba](cruces/CodexBLectorDeReserva.lean).

## El máximo se obtiene sin buscar en toda la órbita inversa

En cada una de las 18 filas, \(w(n)=w(0)+Bn\) y
\(T^{44}w(n)=g+3^h n\), con \(0\le g<3^h\).
Se verifican en el representante g dos propiedades de **todos** los
viajeros v que llegan exactamente en 44. Se tiene \(v\le w(0)\) y
\(2+\text{peso}_{44}(v)\ge h\). Se recorren 28 pasos inversos y se
usa la inyectividad en W de la fecha 16. El cálculo independiente
suma 90 orígenes para los 18 representantes.
[Verificador](cruces/CodexBMaximoEnBase.lean) y
[certificado de los máximos](cruces/CodexBDieciochoMaximos.lean).

Escríbase cualquier otro visitante como \(u=r+Bk\), con \(0\le r<B\),
y sea \(s=2+\text{peso}_{44}(r)\). Entonces

\[
 T^{44}u=g'+3^s k=g+3^h n,\qquad 0\le g'<3^s.
\]

- Si \(s\le h\), el representante g tiene un visitante
  \(r+B\lfloor g/3^s\rfloor\) de exponente s. Por la comprobación
  anterior, \(s=h\). La división euclídea da \(k=n\), \(g'=g\)
  y la comparación en g da \(r\le w(0)\).
- Si \(s>h\) y \(n>0\), se tiene \(k<n\) y por tanto
  \(u<Bn\le w(n)\). El caso \(n=0\) se comprobó directamente.

Así \(w(n)\) es el mayor para **cada** índice. [Prueba](cruces/CodexBMayorPorPunto.lean),
`levanta` y `mayor`.

## Por qué gana para cada N

Si el mayor viajero que respalda z es menor que N, cualquier elección
que respalde z tiene que gastar un permiso bajo N. Los puntos críticos
distintos requieren viajeros distintos porque \(T^{44}\) es una función.
El [criterio de R77](CodexBOmisiones.md) obliga a los competidores
locales a respaldar todos los puntos. Por ello la comparación vale
simultáneamente para todo N. Si dos selecciones empatan para todo N,
la diferencia entre N y \(N+1\) obliga a que ambas decidan lo mismo
para cada viajero. [Prueba](cruces/CodexBReservaMinima.lean),
`red`, `dieciocho`, `una_vez`, `cuenta`, `minimo` y `unica`.

## Precisión necesaria

Raíz → 6800 padres → 18 subfamilias de 28 bits → dentro de ellas
se leen hasta 16 bits y 13 tritos adicionales. El período común
**mínimo** de esta elección en el índice t de cada padre es

\[
 D=2^{44}3^{13}.
\]

Por [suficiencia](cruces/CodexBPeriodoDeReserva.lean), cambiar t en
un múltiplo de D conserva la subfamilia y mueve el destino por un
múltiplo de \(2^{16}3^{29}\). Así conserva tanto la lista ternaria
como el test de origen. Para la [necesidad](cruces/CodexBMinimoDeReserva.lean),
cambiar t por \(t+D/2\) altera la decisión en el padre 32103, índice
2580608120219172. Cambiarlo por \(t+D/3\) la altera en el padre
247527, índice 40597136478786. El máximo común divisor de dos períodos
es período. Por tanto cualquier período, incluso con otros factores
primos, es múltiplo de D.

Este resultado decide si el viajero puede servir en 45. No da un
período para decidir si es el menor de su componente.

## Cuántos permisos quedan

**Recuento exacto** de [las fracciones por padre](evidencia/CodexBClasesCriticas.txt).
En el bloque con exponente h, cada hoja compatible de H tritos
aporta \(3^{h-H}\cdot64176/65536\) del bloque. Los índices rechazados
por pertenencia del destino a W se cuentan con los 16 bits adicionales.
La multiplicación por \(3^h\) permuta los residuos binarios.

| Referencia | Fracción autorizada |
|---|---:|
| Dentro de los 18 bloques completos de R75 | \(4228996513/39182082048\) |
| Dentro de W | \(4228996513/3973413801042955468800\) |

Queda aproximadamente el 10,79 % de aquellos 18 bloques. Las
fracciones cuentan permisos en períodos completos. No se extrapolan
a tasas de descenso de fase 4.

El cálculo se repite con `python3 -IB control/CodexBClasesCriticas.py`
y `python3 -IB control/CodexBMaximos.py`. El segundo coteja también
el certificado de los máximos con el módulo que genera `--lean`.
