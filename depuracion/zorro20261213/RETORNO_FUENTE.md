# Ratón, Leonas, Cigarras y Vicuñas · Detectar ciclos por el regreso a una fuente

16 de diciembre de 2026 · C121, B112 y A111 · [RetornoFuente](RetornoFuente.lean) · [Evidencia](evidencia_extremos.txt)

## Un grafo sin plazos

Usar T en positivos, x/2 en pares y (3x+1)/2 en impares, incluso después de 1. S(x) son las hojas de todas las [bajadas](HUELLAS_PREFIJO.md) desde x. Escribir x ⇝ y si para algún i≥0 se baja desde Tⁱ(x) hasta y, incluyendo la ruta vacía. Es una relación transitiva por [traslado](TRASLADO_BAJADAS.md). Se denota por sₙ el terminal único de 16n+11 y por wₙ el valor 18n+13, n≥0. Cada terminal mayor que uno aparece para un único n.

Formar el grafo de terminales con todos los arcos sₙ → t para t∈S(wₙ), sin lazo en 1. Para un terminal t se tiene x ⇝ t si y sólo si se puede ir desde S(x) a t por cero o más arcos. La ida se demuestra por inducción en la fecha. Si se añade una hoja al pasar de a a T(a), la [regla de salida](SALIDA_TERMINAL.md) la sitúa en S(wₙ) con sₙ∈S(a). Cada arco tiene una realización por T y bajadas, lo que prueba el regreso.

## El criterio

**Existe una órbita que repite y evita 1 si y sólo si para algún n se tiene wₙ ⇝ sₙ.** Por la equivalencia anterior esto pide que el terminal pueda volver a sí mismo por un camino no vacío. Una vuelta así da [ventaja positiva](PARES_RELATIVOS.md) sobre el propio origen y obliga a repetir en T. Si hubiera llegada a 1, la cuenta de pares hasta la primera llegada decrecería estrictamente en cada arco, imposible en una vuelta.

Para la necesidad, desde una órbita que repite sin tocar 1 se elige cualquier [traza](ALTERNATIVA_TERMINAL.md). Debe repetir sin visitar 1. Si repite sₙ se conserva la parte entre las dos apariciones, que empieza eligiendo una hoja de wₙ. El criterio caracteriza la obstrucción cíclica y deja abierta su exclusión. El [diccionario](DICCIONARIO_FUENTE.md) precisa qué punto sería periódico.
