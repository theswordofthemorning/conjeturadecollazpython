# Ratón, Leonas, Cigarras y Vicuñas · Salidas y descenso entre alturas

16 de diciembre de 2026 · C96, B87 y A86 · [Red interior](RED_INTERIOR.md) · [Inducción](INDUCCION_IMPARES.md) · [Control](CONTROL_FIBRA_TOTAL.md)

Tomamos T positivo incluso tras 1, L=2^(h+1), h≥13 y H≥⌊6h/5⌋. Una **salida** de la componente de x es un destino xⱼ no admitido al que regresa por primera vez algún lado xₗ de esa componente. La órbita de x no tiene por qué pasar por xₗ.

## Qué fuerza la ausencia de salida

Si no hay salida, desde cualquier visita de la órbita de x a un lado de su componente se obtiene otra visita estrictamente posterior. Se toma el primer regreso de ese lado y se usa el enlace interior. Esto empieza en fecha cero.

Si no se repite un valor en esas visitas, para cada natural n hay una fecha a partir de la cual todos los valores visitados en la componente son al menos n. La inducción empieza en cero. Para pasar de n a n+1 basta dejar atrás la única aparición posible de n. Tomando n=81L+21 se contradice la cota de los lados admitidos. Así la componente tiene una salida o la órbita entra en un ciclo. [SalidaInterior](SalidaInterior.lean) conserva explícitamente ambas alternativas.

Para x de código positivo v sin elegido menor en su componente, la repetición obtenida ocurre en un valor mayor que 2. En efecto, entre los lados admitidos el único valor menor o igual a 2 es x₀, cuyo código elegido es cero. No se descarta la existencia de ciclos mayores.

## Transferencia y descenso

Si xⱼ es una salida, entonces x llega a uno si y sólo si xⱼ llega a uno. Los lados de la componente se reúnen bajo T y la órbita de xₗ pasa por xⱼ. Por tanto, basta resolver **una** salida de cada componente que las tenga.

Sea g≥h una altura en que xⱼ ya está admitido y K≥max(H,⌊6g/5⌋). Los caminos antiguos permanecen. El regreso de xₗ a xⱼ ahora es interior y su enlace conecta x con xⱼ. Si en esa red xⱼ tiene camino a un elegido de código u<v, la inducción estricta sobre elegidos resuelve v. El menor se compara con el código inicial, aunque las alturas y los índices intermedios hayan aumentado.

[PendienteInterior](PendienteInterior.lean) certifica el paso y sus hipótesis. Falta una razón uniforme que produzca un elegido menor o resuelva la salida por otra vía. Una sucesión de salidas a alturas crecientes sin descenso no concluye la inducción. También queda el caso de ciclo sin salida.

[Axiomas y controles](evidencia_fibra_total.txt)
