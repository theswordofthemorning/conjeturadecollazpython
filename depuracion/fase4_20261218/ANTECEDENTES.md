# Apuntes de los primeros cortes de fase 4

Texto histórico conservado hasta la tanda 51. Para los resultados y
las indicaciones vigentes ver el [estado actual](ESTADO.md).

## Antecedentes desde el inicio de fase 4

**Siguen abiertos 6800 padres.** El primero es 212383+589824t para todo
t natural. Probar una reunión con cualquier positivo menor basta para
cada t. Exigir la reunión con la propia base reforzaría la pregunta
hasta hacerla equivalente a Collatz.

Se está contrastando la salida común de dos imitaciones en el piloto y
el cierre de palabras de paridad en los mapas hermanos. Se mantienen
separados el ejemplo, la identidad para cada parámetro y el aporte
neto de nuevas familias. Las cuentas de la fase 3 que usan el
certificado grande de Banthia siguen sujetas a su recompilación local.


## Balance tras F4-20

[Resumen y límites](BALANCE.md) · [Piloto en seis niveles](PILOTO.md) · [Cálculos reproducibles](CONTROL.md)

La primera comparación dio cuatro reglas estructurales en veinte
tandas. La referencia A307 a A326 dio nueve. Las unidades de trabajo
difieren. La serie no acredita una mejora de productividad.

[La segunda imitación](SEGUNDA.md) aporta nueve progresiones completas
en cada uno de los cinco restos congruentes con 15775 módulo 65536.
Sobre la criba global de fase 3 a 46, la [ganancia neta](DESCUENTO.md)
lleva la cobertura de reunión con menor a **99,90821407835503 %**.
Los cuatro módulos Lean de fase 4 se verifican independientemente.
Ninguna de estas reglas retira un padre completo.

La siguiente pregunta es cómo cubrir el resto de las salidas con
\(k\ge9\) sin depender de que \(a\) sea menor y cuánto de esta idea
sobrevive fuera de las cinco casas. La [planilla](tandas.json)
conserva los intentos y los límites.

## F4-27 a F4-29 · Los 6800 a la vez

[Relevo en las cinco casas](CUATRO.md) · [La construcción en todos los padres](CIUDAD.md) · [El descuento](APORTE.md)

**Lean 4.35.0-rc2.** Para cada padre de `QuinceMenos.pendientes` y
cada elección de al menos 26 vueltas de −5, espera final y lado de
reunión, hay una progresión infinita que se reúne con un positivo
menor sin haber bajado de la altura inicial. Los dos sitios son
distintos en la fecha anterior con ese desfase de relojes.
[`porPadre`](lean/PadresCiudad.lean) comprueba la lista y la fórmula.

En 6130 de los padres hay ganancia frente a las marcas globales a
46. Es muy pequeña al imponer 26 vueltas. **Quedan abiertos los
6800 padres.** La siguiente cuestión es qué gana cada casa si se
permite bajar y se conserva sólo la cita.

## F4-44 · Prolongar una clase sin perder su signo

[Precisión creciente](PRECISION.md) · [Prueba tras un corte](TRAS_CORTE.md) · [Aporte por padre](MARGEN.md)

El piso de reunión con menor llega por dos recuentos exactos externos
a **99,90875834448750 %** aproximado. Se conservan los precios hasta
46 y se añaden citas de longitud variable posteriores al corte.
Las 6800 casas aportan familias nuevas, incluidas las 670 anteriores.
**Siguen abiertas las 6800.**

[Lean](lean/TrasCorte.lean) prueba que toda clase física con las
condiciones de pendiente y signo indicadas admite una progresión
de citas para cada espera de cuatro o más impares. En una clase de
pendiente \(\lambda\) y signo fijado se cubre una fracción mayor
que \(1/(432\lambda)\). La pregunta es qué impone la evasión de
estas citas a un mismo entero en los cortes sucesivos.

## F4-51 · Qué consigue un solo paso

[El visitante de reloj uno](VISITA_UNIFORME.md) encuentra al menos
un 20,99 % del resto tras precios y cinco casas por la tabla uniforme.
Su alcance completo en ese resto es aproximadamente 34,0796560191 %.
Junto a la base da un piso de 99,9397548696 % entre todos los positivos
para reunión con menor. El origen puede seguir caminando después de 46.
El visitante da un solo paso. La prueba uniforme usa Lean. El intervalo
final se calcula por dos vías. Hay 6800 padres abiertos.
