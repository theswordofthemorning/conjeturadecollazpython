# Ratón, Leonas, Cigarras y Vicuñas · Cualquier lado acaba alcanzando la salida

16 de diciembre de 2026 · C112, B103 y A102 · [Lean](ProlongacionTotal.lean) · [Traslado](TRASLADO_BAJADAS.md) · [Orden](ORDEN_HUELLAS.md) · [Evidencia](evidencia_prolongaciones.txt)

## El propio origen alcanza la marca

Sea T positivo con x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. Fijar L y H y un lado admitido x. Si su componente tiene un sumidero sₙ distinto de 1, **existe una fecha i>H en la propia órbita de x desde la que se baja a 24n+17**. Se admite una ruta vacía. La afirmación no exige llegada a 1, aciclicidad en otras componentes ni aumento de L.

En el grafo funcional de terminales, la hoja elegida e(x) llega al sumidero por un prefijo finito. Se usa [orientada](SumideroTerminal.lean), que sólo requiere un terminal sin flecha en esa componente. Cada arco de sₘ a e(18m+13) se realiza desde sₘ por la racha impar hasta 24m+17, la bajada D y una ruta de bajadas. Por [transitividad](TrasladoBajadas.lean) todos esos tramos se trasladan a la órbita original de x. Se aplica lo mismo al último tramo desde sₙ hasta su marca. La fecha debe superar H porque la marca aún no estaba usada. [marcaPropia](ProlongacionTotal.lean) formaliza este hecho.

Por lo tanto, si se permiten fechas crecientes y un mínimo sigue pendiente con sumideros sucesivos distintos de 1, ningún sumidero fijo puede retenerlo indefinidamente. Cada marca activada permanece activa. Si se llegara a una componente sin sumidero, el argumento de renovación ya no se aplica. Una renovación sin fin también permanece abierta.

## Una misma sucesión para todos los lados

Sea B el conjunto de terminales de una componente inicial. Para x en ella, sea F∞(x) la unión de B con todos los terminales alcanzados por bajadas desde cualquier fecha futura de x. Este conjunto admite la siguiente descripción sin plazos.

1. Incluir B.
2. Cuando se haya incluido sₙ, incluir todas las hojas de 18n+13.
3. Tomar la unión de todas las etapas finitas.

En efecto, F∞(x) es cerrado bajo esta regla. Si sₙ procede de la trayectoria de x, se aplica el traslado. Si pertenece a B y su marca estaba activa, ambas ramas estaban ya conectadas a x. Si faltaba, se usa el primer apartado. En sentido contrario, cualquier conjunto cerrado que contenga B cubre por inducción todas las fechas. Para cada novedad la [fórmula de salida](SALIDA_TERMINAL.md) añade una de esas ramas desde un sₙ ya presente. Así se obtiene exactamente el menor conjunto cerrado. [avanzar, iteraciones y cualquiera](ProlongacionTotal.lean) formalizan el cierre y la igualdad de las uniones para dos lados cualesquiera.

Es más, **cada etapa finita de un lado aparece entera en cualquier otro de la misma componente**. Cada etapa añade sólo un número finito de terminales, porque cada bajada decrece y hay a lo sumo cuatro hijos. La igualdad de las uniones da un plazo común para cubrirlos desde el otro lado. [Sin saltos](RITMO_HUELLAS.md) da una fecha en que hay igualdad exacta. Se conserva la sucesión de contactos al borrar las repeticiones. Sólo cambia el reloj.

La conclusión distingue dos situaciones. Sin plazo se puede elegir de antemano cualquier representante, incluido el propio código mínimo. Con plazo fijo el [testigo exterior](TERCERO_EXTERIOR.md) muestra el riesgo de ignorar otros lados. Ninguno de estos resultados obliga a que las etapas futuras toquen un elegido menor.
