# Victus2 y el paso que una reunión no puede omitir

18 de diciembre de 2026 · [Reproducción](comprobar.sh) · [Axiomas](evidencia/axiomas.txt)

**Resultado nuevo.** Fijar una unidad a>8, es decir, 3∤a. Para q≡19 módulo 24 comparar 4q−2 y 4q−1. Si se dan reuniones de los dos puntos para todos esos q salvo una lista con suma de recíprocos finita, entonces **una sublista de peso armónico infinito exige atravesar a→T(a)**. Vale cada vez que se elige a, incluso con relojes ilimitados e incluso encadenando reuniones. La afirmación no exige que una sola reunión pase por todos los valores a la vez.

En particular se puede tomar a=212383+589824t para cualquier t fijo. Para cada miembro impar m>8 de los otros padres sirve m cuando es unidad y T(m) en el resto de los casos. La [prueba en Lean](lean/PasoNecesario.lean) no presupone que exista una reunión global ni que haya contraejemplos. Es una exigencia sobre las rutas. **No retira ningún padre.**

## C · Qué señal permitiría cerrar

En positivos, T divide al par por dos y transforma al impar x en (3x+1)/2, incluso tras pasar por 1. Dos números son de la misma clase cuando se encuentran a dos fechas independientes. El mapa ordinario C sin el atajo define las mismas clases. El mínimo de una clase es su menor positivo, que puede estar en otra rama.

En Victus2, F(x) significa que el mínimo de la clase de x pertenece al padre bajo examen. Una marca de F ocurre en q≡19 mod 24 cuando F(4q−2) y F(4q−1) discrepan. La serie sobre las marcas con término 1/q es finita si y sólo si se retira ese padre. En el caso global basta acotar las parejas sin encuentro. En intervalos [32ⁿ,32ⁿ⁺¹) la cota Bₙ₊₁≤31 Bₙ+C·30ⁿ es suficiente para la sumabilidad. Sigue abierta la cota sobre la lista realmente necesaria.

## B · Una prueba de sensibilidad al quitar un paso

Sea Fₐ(x) la propiedad de visitar a bajo T en alguna fecha, incluida cero. Este color puede cambiar al salir de a y es invariante en todo otro paso. [Visita.lean](lean/Visita.lean) verifica también que, mientras x>a, avanzar por C conserva Fₐ. Tras un impar, el sitio omitido por el atajo está por encima de a.

La densidad común en progresiones de Fₐ existe por cutoff_density de Banthia, ya que el color es invariante desde a+1. Es positiva por first_landing con umbral y destino a. También es positiva la densidad del complemento. Para verlo tomar k=⌊log₂ a⌋.

* Si 2ᵏ<a, usar b=2ᵏ. Su órbita se reduce a 1 y 2 sin tocar a.
* Si 2ᵏ=a, usar b=5·2^(k−3). Tras las mitades llega a 5 y luego a 8, 4, 2, 1 bajo T. Aquí importa tomar T para definir la visita, pues C(5)=16.

En los dos casos a/2<b≤a y 3∤b. La primera entrada ordinaria en [1,a] por b tiene densidad positiva. Esta población evita a bajo T. Las dos densidades se justifican en la versión [13d5a773 de Banthia](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Results.lean) y el enlace formal está en [PasoNecesario.lean](lean/PasoNecesario.lean).

La ampliación de las 129 rutas permite cualquier indicador f cuya serie de errores

    ∑ |f(Tn)−f(n)|/(n+1)

sea finita. Las comparaciones exactas se reemplazan por igualdad salvo diferencias con esa misma sumabilidad. La desigualdad triangular permite encadenarlas y las sustituciones afines de pendiente positiva preservan la condición. [Flexibles.lean](lean/Flexibles.lean) exige pendientes positivas incluso en las aristas libres. [El generador](control/tablas_flexibles.py) reutiliza las palabras originales, con su huella comprobada. Si la serie de las marcas fuese finita, se deduciría variación armónica finita entre cada índice binario y su padre para la sucesión f(2i+1). Esto contradice la densidad impar estrictamente entre cero y uno, por el argumento de los intervalos descendientes de Victus2. [Divergencia.lean](lean/Divergencia.lean) hace esa deducción. Aplicada a Fₐ, sólo hay un posible término de error.

Un encuentro sin usar el paso de salida de a preserva Fₐ. Puede terminar en a. Si los dos lados lo visitan, basta detener cada uno en su primera visita. Si ninguno lo visita, todo encuentro evita el paso. Por tanto existe encuentro que evita ese paso si y sólo si hay encuentro y ambas respuestas coinciden. La condición se conserva en cadenas finitas. Las discrepancias de Fₐ tienen suma de recíprocos infinita. Quitar una sublista de peso finito conserva esa divergencia.

Esto explica por qué una marca de visita puede ser abundante aun para a=212383, cuya visita posterior a 1 está certificada. La marca del mínimo de clase usada para retirar el padre es distinta. Una exclusión aritmética de ambos extremos, como Fuera en Victus2, queda fuera de la prohibición sobre reuniones.

## A · Controles y alcance de los porcentajes

La revisión inicial cotejó 69 huellas internas de las 70 entradas recibidas. Coincidieron las 1.596 fuentes fijadas con el repositorio de Banthia. Se compilaron Level.Descent.Results, los once módulos recibidos y los cinco módulos nuevos, incluida la tabla generada. Las 34 consultas de axiomas exteriores y las 43 locales del relevo coinciden con el archivo recibido. Las 15 consultas adicionales tampoco requieren sorryAx ni reducción nativa. [Registro de la revisión inicial](evidencia/validacion.txt) y [contraste con fracciones](evidencia/cotas.txt).

En los positivos y en el piloto, el 99,901 % da una cota de frecuencia para visitar un positivo menor que 2⁵⁶⁵ y el 99,9671 % usa 2⁶⁴⁰. Son dos pisos distintos. Ninguna cota certifica por sí sola la llegada a 1.

Ejecutar `bash comprobar.sh` desde esta carpeta para verificar los archivos, reconstruir las 6800 filas y generar `Tablas.lean` y `Palabras.lean` en un directorio temporal. El [generador](control/tablas.py) usa las tres tablas de rutas del laboratorio. La [tabla flexible](control/tablas_flexibles.py) y la aritmética de los nueve umbrales se comprueban con Python.

Para recompilar también los teoremas que importan `Level.Descent`, pasar como primer argumento el directorio de las fuentes de Banthia en la revisión citada y con sus dependencias de Lake disponibles. Esta opción usa Lean 4.35.0-rc2 y verifica las [92 consultas de axiomas](evidencia/axiomas.txt). La [continuación de Victus3](../victus3_20261218/INFORME.md) trata la masa de los grupos a corte finito.
