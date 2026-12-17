# Ratón, Leonas, Cigarras y Vicuñas · El último contacto con la componente antigua

16 de diciembre de 2026 · C124, B115 y A114 · [UltimaHojaAntigua](UltimaHojaAntigua.lean) · [Evidencia](evidencia_extremos.txt)

## Una frontera temporal exacta

Trabajar con T positivo continuado después de 1 y la [red](RED_HUELLAS.md) de lados 9k+2 y 81k+20 con k<L y fechas 0…H. Sea x un lado con un terminal sₙ en su componente B, sin marca 24n+17 activa. Supóngase que Tᴷ(x)=Zₙ=27n+20 para K≥2, como ocurre al [salir de la componente](SINCRONIA_HUELLAS.md).

**S(Tᴷ⁻²(x)) contiene sₙ. Alguna fecha posterior a K−2 aporta una hoja de B si y sólo si Zₙ es periódico.** Si eso sucede, x acaba en un ciclo que evita 1. En particular, para órbitas que llegan a 1 y para las divergentes, la última fecha con una hoja de B es K−2. El caso de una órbita que simplemente acaba en un ciclo no trivial no garantiza que este Zₙ concreto pertenezca ya al ciclo.

## Prueba

El [diccionario](DICCIONARIO_FUENTE.md) recupera sₙ en K−2. En K−1 sólo cabe wₙ=18n+13 o 2Zₙ. El segundo es par y 1 módulo 3, por lo que sus hojas son las de Zₙ. Toda hoja t desde K−1 en adelante verifica wₙ ⇝ t. Si está en B, desde t hay un camino orientado de flechas activas hasta el sumidero sₙ. El traslado da wₙ ⇝ sₙ. Por el diccionario, Zₙ es periódico.

Si vuelve Zₙ en tiempo positivo, dos fechas antes de la nueva visita reaparece sₙ. Es una hoja antigua posterior al límite. En ese caso el [criterio de la fuente](RETORNO_FUENTE.md) da repetición sin llegada para sₙ y por reunión también para x.

[El censo](CONTROL_EXTREMOS.md) revisa la última fecha en cada uno de los 419 655 lados fuera de la base, incluyendo los que no salen en las primeras cinco ampliaciones.
