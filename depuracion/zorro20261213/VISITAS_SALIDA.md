# Ratón, Leonas, Cigarras y Vicuñas · La única visita intermedia de la salida

16 de diciembre de 2026 · C138, B129 y A128 · [VisitasSalida](VisitasSalida.lean) · [Evidencia](evidencia_barrera.txt)

T divide por dos cada par positivo y toma (3x+1)/2 en cada impar, también después de 1. Se cuenta una visita en la fecha i cuando Tⁱx≡20 módulo 27. Se cuentan fechas distintas aunque sus valores coincidan. La [fuente n](DICCIONARIO_FUENTE.md) tiene valor Zₙ=27n+20.

## Separación

Desde el residuo 20 se pasa a 10 o 17 módulo 27. En el segundo paso los residuos posibles son 5, 2, 22 y 26. Dos visitas distintas distan al menos tres pasos.

## Qué deja el tramo de salida

Sea a el valor inmediatamente anterior a la [primera salida](SALIDA_TERMINAL.md) de un lado, de fuente n. La reducción admite dos finales y un paso recursivo. En cada fila se da el tramo posterior a a.

| a | Valores sucesivos |
|---|---|
| 16n+11 | 24n+17, 36n+26, 18n+13, Zₙ |
| 32n+23 | 48n+35, 72n+53, 108n+80, 54n+40, Zₙ |
| 16k+3 | 24k+5, 36k+8, 18k+4, 9k+2=T(6k+1) |

En los finales, desde la segunda posición hasta antes de Zₙ sólo hay residuos 8 y 4 módulo 9. En la tercera fila las posiciones dos y tres tampoco sirven. La cuarta da una visita exactamente para k≡2 módulo 3. Desde ahí se emplea el tramo del hijo 6k+1 con desplazamiento tres. Ese hijo vale uno módulo tres, lo que impide una segunda excepción interior.

Así, antes del encuentro y a partir de la segunda posición, la única visita intermedia posible ocurre en posición cuatro y exige a=16k+3 con k≡2 módulo tres. En tal caso Ta no es visita, pues 24k+5≡20 módulo 27 exigiría k≡4 módulo nueve. La prueba en Lean construye una llegada a Zₙ y acota todas las posiciones anteriores. Para [la primera llegada](DEMORA_VISITAS.md) basta restringir el intervalo. No se usa terminación.
