# Ratón, Leonas, Cigarras y Vicuñas · Una bajada para la primera visita

16 de diciembre de 2026 · C123, B114 y A113 · [PrimeraPrevia](PrimeraPrevia.lean) · [PrimeraVertical](PrimeraVertical.lean) · [PrioridadVisita](PrioridadVisita.lean) · [SelectorPrimera](SelectorPrimera.lean) · [Evidencia](evidencia_extremos.txt)

## Regla de elección

En T positivo continuado tras 1, fijar x≥1 y considerar la primera fecha j≥2 con Tʲ(x)≡20 módulo 27. Se decide su existencia con una sola ruta estrictamente decreciente.

1. Mientras el valor a sea 2 módulo 3, elegir R hacia (2a−1)/3.
2. Si R no está permitida, dar cualquier paso disponible entre P, D y V. Volver al paso 1.
3. Detenerse en un terminal s. Si s=1 no existe tal j. En otro caso escribir s+1=2ᵏu con u impar y 3ᵏu=36n+27.

Todos los desempates permitidos terminan en el mismo s. El valor visitado es Zₙ=27n+20 y la fecha exacta es

    j = k + 2 + #P + 2·#D + #V − #R.

La segunda fecha es esencial por el [diccionario](DICCIONARIO_FUENTE.md). Para la primera vuelta positiva desde Zₙ se inicia la regla en wₙ=18n+13 y se resta uno a la fecha, pues T(wₙ)=Zₙ. El terminal elegido da exactamente el destino del primer regreso o 1 en ausencia de retorno. Este cálculo termina por descenso de a. Repetir retornos sin límite plantea todavía el problema global.

## Justificación

Trabajar dos fechas antes de la visita, es decir, con la primera previa de cualquier índice. [PrimeraPrevia](PrimeraPrevia.lean) prueba directamente que la hoja de esa primera previa está ya en S(x), por inducción en el tiempo y los tres casos de reducción. El cálculo de la fecha usa una segunda vía.

- R elimina una entrada impar al pasar de la órbita del hijo a la del padre. Ninguna previa es impar.
- Una P sin R antepone una entrada que no es 2 módulo 3 y por tanto no es previa.
- Una D sin R antepone dos entradas. La primera es impar. Si la segunda fuese previa, la primera sería 24n+17 o 72n+53, ambas 2 módulo 3.
- En V de 2b+1 a b se antepone una fecha. Para b impar se usa T(2b+1)=2T(b)+1 hasta llegar a b≡2 módulo 4. En ese caso 3b+2 es previa de n exactamente cuando lo es b. Ni T(b) ni T(3b+2) son previas. Al paso siguiente se reúnen ambas órbitas.

La racha final de sₙ hasta la primera previa consume k pasos impares. [PrioridadVisita](PrioridadVisita.lean) suma los costes con dos naturales para permitir el signo negativo y [SelectorPrimera](SelectorPrimera.lean) prueba la equivalencia, la fecha y la unicidad. Al alcanzar 1 la propia ruta da llegada, aunque se esté buscando una visita a otra clase.

El [control exhaustivo](CONTROL_EXTREMOS.md) incluye todos los desempates hasta 65 536. En el otro extremo se necesita [otra prioridad](SELECTOR_FINAL.md).
