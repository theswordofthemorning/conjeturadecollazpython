# Ratón, Leonas, Cigarras y Vicuñas · Un plazo al evitar 20 módulo 27

16 de diciembre de 2026 · C101, B92 y A91 · [Regresos](BIYECCION_RETORNO.md) · [Evidencia](evidencia_persistencia.txt)

## Cruce con la literatura

[Monks, Monks, Monks y Monks, teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) establecen que todo ciclo no trivial o trayectoria divergente de T visita 20 módulo 27. Usamos T par igual a la mitad e impar igual a (3x+1)/2, incluso tras 1. En la versión de arXiv consultada, la frase de la prueba que limita las apariciones de 26 a una se debe matizar. Por ejemplo 107→161→242 conserva tres veces el resto 26. El resultado se recupera separando esa racha finita.

Si a≡26 y a+1=2ʳu con u impar, se permanece en 26 en las fechas 0…r. En r+1 se está en 13 y en r+2 en 20, módulo 27. En efecto 27 divide a u. En cada paso impar se cambia un factor 2 por un 3 en a+1. El primer par tiene la forma 3ʳu−1. Su mitad es 13 módulo 27 y en ambas paridades el siguiente valor es 20. [MarcaPendiente.bloque](MarcaPendiente.lean) incluye r=0. En particular hay rachas arbitrariamente largas tomando a=27·2ʳ−1.

## Una alternativa que sí tiene plazo fijo

Sea x>1 coprimo con 3, de resto inicial distinto de 26. Si en las fechas 1…40 se evitan 1 y los restos 20 y 26, entonces **10T⁴⁰(x)<x**. En un lado x≡2 módulo 9 vale incluso 20T⁴⁰(x)<x. Se permite que el propio origen sea 20 módulo 27.

| Restos módulo 27 | W |
|---|---:|
| 1, 7, 10, 16, 19, 25 | 729 |
| 2, 5, 11, 14, 20, 23 | 405 |
| 4, 8, 13, 17, 22 | 225 |
| 26 | 125 |

En un paso permitido de a a b, se verifica 5W(b)≤9W(a) si a es par y 16W(b)≤9W(a) si es impar. Basta decidir los 54 residuos con paridad. Para a impar se tiene a≥5 y b≤8a/5. En ambos casos 10W(b)b≤9W(a)a. Tras 40 pasos se usa 10·729·9⁴⁰<125·10⁴⁰ o bien 20·405·9⁴⁰<125·10⁴⁰. [PesoVeintisiete](PesoVeintisiete.lean) verifica las dos cotas. Los pesos se eligieron para esta prueba, sin pretensión de optimalidad.

Repetir bloques hasta visitar 1 o los dos restos. Cada bloque completo sin visita divide la altura numérica por más de diez. Desde 26 se aplica la fórmula anterior. [VisitaVeintisiete](VisitaVeintisiete.lean) prueba por inducción fuerte que todo coprimo con 3 que no llega a 1 tiene una visita positiva a 20 módulo 27. Para un múltiplo de 3 basta dividir hasta el primer impar y dar su paso impar. Junto con la inducción sobre elegidos se obtiene la equivalencia de Collatz con la llegada de todos los 27j+20.

## Qué añade en el laboratorio

En un elegido positivo v=2k o 2k+1 sin descenso, 2Tⁱ(z)+1≥9k+2 para i≤H, con z su origen. Si fallase, se compartiría una hoja con un izquierdo de índice menor que k, que a su vez tiene un elegido de código inferior. Así el factor 20 es incompatible con seguir pendiente si H≥40. [MarcaPendiente.suelo y cuarenta](MarcaPendiente.lean) lo certifican.

Para esos elegidos hay una regla anterior más precisa. Su índice izquierdo l≡1,5,7 módulo 8 da xₗ impar y T(xₗ)≡17 módulo 27. En las clases 1 y 5 el paso siguiente da 26. En la clase 7 da 22 y el tercero da 20, pues (3xₗ+1)/4 es impar. La [biyección del regreso](BIYECCION_RETORNO.md#las-tres-ramas) ya situaba el destino en 27n+20. En las 138 194 entradas medidas, 105 126 entran por 26. La primera visita positiva a 20 alcanza una fecha máxima de 24.

El potencial sirve en **valores intermedios** donde ya no se conoce la clase inicial. Para usarlo entre dos alturas falta transformar la visita en un encuentro de [prefijos](ENCUENTRO_MARCAS.md) con un elegido menor. El mero resto 20 no lo garantiza.
