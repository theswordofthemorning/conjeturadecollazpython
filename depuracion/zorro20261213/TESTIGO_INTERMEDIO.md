# Ratón, Leonas, Cigarras y Vicuñas · Certificados de separación entre récords

17 de diciembre de 2026 · C211, B202 y A201 · [Bloque de nueve pasos](BLOQUE_INTERMEDIO.md) · [Evidencia](evidencia_testigo_intermedio.txt)

En la cadena activa bajo M desde un mínimo m>1, contar en Lₘ(S) las flechas de precio ≤S. Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Para m uniforme entre los mínimos hasta X y las [hipótesis del ritmo de récords](RITMO_RECORD.md), con probabilidad tendiente a uno,

    Lₘ(S) ≥ 0,807597099148 ln(S/X)

simultáneamente para b≤ln(S/X)≤ln(M/X) si b→∞ y b≤ln(M/X). El coeficiente se redondea estrictamente hacia abajo. Se trata de una cota inferior. El ritmo de los récords solos es λ≈0,7263297561.

## Dos tipos de testigo

Sea cₙ=24n+17 un precio récord de la cadena y cₖ el siguiente récord activo, detectados por las visitas a zₙ=27n+20 y zₖ. Para obligar una flecha intermedia basta impedir que sₖ pierda la condición de mínimo en cₙ.

- En el primer test, sₖ=18l+13 y l<n, como en el [bloque de nueve pasos](BLOQUE_INTERMEDIO.md).
- En el segundo, hay un origen 0<y<sₖ con y≤cₙ−1 y primer evento exterior k bajo cₙ−1. El [detector](DETECTOR_TECHO.md) conecta y con sₖ a ese techo. [TestigoIntermedio](TestigoIntermedio.lean) prueba el criterio, incluida la lectura de las marcas desde la segunda fecha física.

## Cálculo por clases completas

El [programa](control_testigo_intermedio.py) parte de zₙ y extiende las palabras de paridad. Tras d bits y w unos se tiene una familia

    n=2ᵈa+b,     Tᵈ(zₙ)=27·3^w a+v,     a≥0,     0≤b<2ᵈ.

Para continuar sustituir a por 2a o 2a+1. La paridad cambia entre ambas opciones porque 27·3^w es impar. Cada familia es exactamente un cilindro de bits cuyo peso auxiliar es 3^w/4ᵈ. Cuando aparece una visita a 20 módulo 27, el coeficiente y el término independiente se contrastan con los iniciales para toda a≥0. Sólo se continúa si la visita es ≤zₙ en toda la familia. En la primera visita superior en toda la familia se corta la rama con k=3^w a+v′. Se descartan clases dudosas. Esto impide contar un prefijo y una extensión.

Para expresar sₖ como función afín se reemplazan factores comunes de tres en los dos coeficientes de 36k+27 por factores de dos. Se conserva la familia si al parar el coeficiente de a todavía es múltiplo de tres y el término independiente ya no lo es. Restar uno da la fuente exacta para toda a.

Tras el primer test se pueden buscar preimágenes desde zₖ. El inverso par duplica ambos coeficientes. El impar lleva x a (2x−1)/3 cuando es entero en toda la clase. El filtro de búsqueda puede descartar ramas. Para cada éxito se vuelve a recorrer el camino hacia delante y se verifican estos puntos.

1. En cada entrada antes de la llegada el coeficiente de a es par. Por tanto la paridad del término independiente determina la rama de T para toda a.
2. Los coeficientes en las fechas de posible marca son múltiplos de 27. Si el valor es 20 módulo 27, su índice se compara componente a componente con n.
3. Para la órbita inversa reconstruida se comprueba y positivo, menor que sₖ y bajo cₙ−1. Desde la fecha dos hasta antes del final todos los índices de visitas son estrictamente menores que n. La última visita es zₖ.

Las comparaciones de coeficientes son suficientes para toda a≥0. No se exige que los tests detecten todas las separaciones posibles.

## Masa certificada

Con profundidad directa 23 e inversa 19 se aceptan 31059 familias. A denominador común 4²³, el primer test aporta 7292643640497 y el segundo 580751087796. En total

    P = 7873394728293 / 70368744177664 > 0,11188.

La fórmula λ(1+P) del [conteo disjunto](BLOQUE_INTERMEDIO.md), aplicada con el extremo racional inferior de λ, da estrictamente más de 0,807597099148. Se absorbe el margen en el ε de esa fórmula. En la [evidencia](evidencia_testigo_intermedio.txt) se conservan los conteos por longitud, las masas y una huella de los certificados regenerables. La enumeración exacta y la prueba probabilística escrita complementan los criterios locales de Lean.
