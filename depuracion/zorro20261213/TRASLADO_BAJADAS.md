# Ratón, Leonas, Cigarras y Vicuñas · Trasladar las bajadas al final

16 de diciembre de 2026 · C111, B102 y A101 · [Lean](TrasladoBajadas.lean) · [Aplicación](PROLONGACION_TOTAL.md) · [Control](control_ritmo.py) · [Evidencia](evidencia_prolongaciones.txt)

## Una relación transitiva con el mismo origen

En enteros positivos T usa x/2 en pares y (3x+1)/2 en impares, también tras 1. Escribir a▷b cuando para algún i≥0 se llega de Tⁱ(a) a b por una ruta de [bajadas](VecinasPrefijo.lean), posiblemente vacía. **Esta relación es transitiva.** En una mezcla finita de pasos de T y bajadas se pueden hacer primero todos los pasos ordinarios que hagan falta y terminar con bajadas.

Más precisamente, si a baja a b en n pasos, para cada i≥0 algún Tʲ(a) con j≤i+2n baja a Tⁱ(b). Por inducción basta resolver una bajada. La siguiente tabla da el sobrecoste máximo en cada caso.

| Bajada de a a b | Cota de j | Razón |
|---|---:|---|
| P, b=a/2 | i+1 | Un paso de T |
| D, b=(3a+1)/4 | i+2 | Dos pasos de T |
| R, 3b+1=2a | i | Si i>0 usar T(b)=a. Si i=0 conservar R |
| V, a=2b+1 y F(a)≡1 módulo 4 | i+1 | Seguir la racha impar de b |

Para V, si b+1=2ʳv con v impar, F(b)=3ʳv≡3 módulo 4. Mientras b sea impar, T(2b+1)=2T(b)+1 y F(T(b))=F(b). La misma bajada V se conserva. En el primer b par se tiene b≡2 módulo 4. Las fechas cero y uno de b se cubren desde a con V y luego, si procede, P. Para las siguientes vale T³(2b+1)=T²(b). Esto también cubre b=2. [vertical y camino](TrasladoBajadas.lean) certifican la cota.

La transitividad se obtiene aplicando la cota al tramo de bajadas del primer testigo y a la fecha inicial del segundo. Si ambos testigos usan i y j pasos ordinarios y el primero termina con n bajadas, bastan i+j+2n pasos ordinarios desde el primer origen. El [control](control_ritmo.py) prueba las cotas de la tabla por enumeración de las rutas desde todas las fechas pertinentes en 480 590 casos, con a=1…32768 e i=0…10.

## Desde un terminal a su marca

Para el terminal sₙ de la fuente n, escribir sₙ+1=2^(d+2)v con v impar. Se sabe que 36n+27=3^(d+2)v. La racha impar da T^(d+1)(sₙ)=24n+17, como verifica [fecha](TrasladoBajadas.lean). Así, cuando Tⁱ(x) baja a sₙ en r pasos, algún Tʲ(x) con j≤i+2r+d+1 baja a la marca. Vale para cualquier visita concreta del mismo x. Esta cota no presupone que la sucesión de marcas sea finita.

## Cruce con la literatura

[Ansari, definición 1.3](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf#page=3) llama recursivamente suficiente a un conjunto si cada entero mayor que uno de su complemento se reúne con alguno menor. El conjunto de terminales, incluido 1, tiene esta propiedad. En efecto todo positivo no terminal admite una bajada estricta y las cuatro bajadas conservan la reunión de órbitas. El criterio de Ansari ordena los enteros por su valor. La [inducción sobre códigos](INDUCCION_IMPARES.md) usa otro orden y admite valores intermedios mayores. El traslado demuestra además que la órbita de partida puede recuperar por bajadas cada fecha posterior del vecino con un coste explícito. No se afirma prioridad bibliográfica.
