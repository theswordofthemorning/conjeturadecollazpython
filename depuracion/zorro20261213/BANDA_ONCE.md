# Ratón y Leonas · Una banda en la clase 11 módulo 12

15 de diciembre de 2026 · [Definiciones y control de coste](CONSULTAS_NUEVE.md) · [Bandas anteriores](../raton20261212/BANDA_INTERNA.md)

**Basta encontrar bandas buenas que empiecen arbitrariamente lejos.** Para cada entero Y≥1 se piden exclusivamente las reuniones

    2q−1 ∼ 4q−1,     q ≡ 11 módulo 12,     Y ≤ q ≤ 18 874 368 Y.

Si se cumplen en esa banda, todos los positivos hasta 288Y llegan a 1. Por tanto Collatz equivale a que para todo K haya algún Y≥K con la banda completa. La ley ∼ admite dos relojes distintos de T. Para q=12k+11 se pregunta exactamente por la pareja 9k+8 y 81k+74.

## Prueba y alcance

Fijar a entre 4Y y 1536Y. Los [35 caminos](banda_once_20261215.txt) unen a con 2a para g usando las aristas de [Ratón](../raton20261212/Banda.lean). Las únicas consultas son H(q) en la clase indicada y cada una satisface

    a ≤ 4q,      q ≤ 12 288 a.

Ambas desigualdades se verifican en la pendiente y en el término independiente de una misma progresión. Se han usado 757 aristas, de las cuales 120 son consultas. La cota inferior da q≥Y y la superior da q≤12288·1536Y. Así tenemos H en todo el intervalo de 4Y a 384·4Y. Por [Banda.hasta](../raton20261212/BandaIntervalo.lean) esto une a la raíz todos los positivos hasta 72·4Y. La implicación inversa sigue de la reunión universal en 1.

Si un n no llega a 1, cada Y con 288Y≥n obliga a un fallo en la banda. Empezando con tal Y y multiplicando sucesivamente por 18 874 369 se obtienen bandas disjuntas. Habría infinitos fallos en la misma progresión, aunque el contraejemplo inicial fuera único como valor mínimo. El argumento garantiza al menos uno por banda. La [prueba posterior](MULTIPLICIDAD_BANDA.md) da multiplicidad creciente dentro de cada banda alta. Contar caminos alternativos sin comprobar si sus consultas coinciden puede contar varias veces el mismo fallo.

La cota de [consultas hasta 9a](CONSULTAS_NUEVE.md) sirve si se empieza desde los índices pequeños. Aquí se puede prescindir de **todas** las hipótesis sobre índices inferiores a Y. El precio es el extremo superior de la banda. Ninguno de ambos certificados demuestra las reuniones solicitadas.

## Comprobación

Tras IndiceOnce, compilar [BandaOnce](BandaOnce.lean), generar en un directorio temporal incluido en LEAN_PATH y ejecutar

    python3 -B banda_once.py --ruta . --destino "$directorio/TablaOnce.lean" --buscar
    (cd "$directorio" && lean -o TablaOnce.olean TablaOnce.lean)

[Generador](banda_once.py) y [conteo](evidencia_banda_once.txt). Los caminos se buscaron desde ambos extremos y se releyeron desde a. Lean 4.32.2 verifica el recorrido, las desigualdades, la cobertura y el criterio. Los listados de axiomas de bandas, fuera y criterio sólo usan propext, Classical.choice y Quot.sound.
