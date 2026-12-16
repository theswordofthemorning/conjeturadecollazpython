# Ratón, Leonas, Cigarras y Vicuñas · Plazos mínimos de los cinco retrasos

16 de diciembre de 2026 · [Selección](FECHAS_GRAFO.md#los-cinco-casos) · [Aristas](CincoContactos.lean) · [Aislamiento](TrioAislado.lean) · [Mínimos](MinimosCinco.lean) · [Evidencia](evidencia_cinco.txt)

**Las dos decisiones que faltaban al plazo 34 ocurren en 39 para k=1505305 y en 36 para k=1629095.** Se certificaron en Lean las cinco fechas mínimas del criterio del grafo. Son plazos por extremo, con relojes independientes.

## Qué se decide

Para enteros positivos, T divide por dos los pares y lleva n impar a (3n+1)/2. Se continúa tras 1. Para k≥0 escribir x=9k+2, y=81k+20. El prefijo de a contiene Tⁱ(a) para 0≤i≤H. En el [grafo](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones) se conectan todos los sitios de cada prefijo de los dos extremos de cada índice ≤k. Las apariciones de un mismo sitio se identifican. Se unen además los extremos de cada índice estrictamente anterior a k.

Hay éxito si x e y están conectados o si ambas componentes contienen un sitio positivo z con 12(z+1)≤x. Bajo la hipótesis de que cada pareja anterior se reúne, el éxito implica que x e y se reúnen. La fecha del primer éxito es una propiedad del grafo. Una reunión física podría requerir otros plazos.

Los cinco índices pertenecen al grupo fijo de 107 524 pendientes en h=20, H=24 con contacto sólo desde x. En ellos el primer contacto de y ocurre antes del primer éxito, con contacto ya en ambas partes. El lado a de la tabla carece de corte en esa fecha. Su componente contiene además los dos prefijos de l, con p=9l+2 y q=81l+20.

## Dos coincidencias y un corte

Cada fila da Tⁱ(a)=Tʲ(p) y Tᴴ(b)=Tˢ(81m+20). Desde 9m+2 se alcanza el corte tras t pasos. Los índices l y m son menores que el k de la misma fila.

| k | Primer contacto de y | a | l | i,j | b | H mínimo | m | s,t | Sitio del corte |
|---:|---:|:--:|---:|:--:|:--:|---:|---:|:--:|---:|
| 1221447 | 26 | y | 978261 | 26,13 | p | 29 | 92963 | 5,0 | 836669 |
| 1505305 | 26 | y | 1270101 | 26,21 | p | 39 | 652497 | 0,14 | 783881 |
| 1583331 | 25 | x | 593749 | 3,0 | p | 26 | 380858 | 0,2 | 856931 |
| 1629095 | 25 | x | 1374549 | 5,0 | p | 36 | 330637 | 7,13 | 794426 |
| 1913667 | 27 | y | 1724245 | 27,11 | q | 30 | 737340 | 5,9 | 1049846 |

Para k=1505305, y=121929725 alcanza en 26 pasos el sitio 703902170, también alcanzado en 21 desde p=11430911. Desde p, el paso 39 llega a 52852277, segundo extremo de m=652497. El primero llega a 783881 en 14 pasos. El otro lado actual x ya tiene corte en siete.

Para k=1629095 se tiene T⁵(x)=12370943=p. Desde p, el paso 36 alcanza 5649248, adonde también llega en siete pasos el segundo extremo de m=330637. Su primer extremo llega a 794426 en trece. El lado y alcanza el segundo extremo de 696651 en 25 y el primero de ese índice tiene corte en cuatro.

En k=1221447 y 1913667 el propio x tiene corte en 23 y 10 pasos respectivamente. En k=1583331 el lado y alcanza el segundo extremo de 75231 en 25 y el primero ya está bajo el corte en la fecha cero.

En las cuatro primeras filas se prescinde de la arista que une p y q. La igualdad con b=p permite continuar directamente desde a durante i+H−j pasos, respectivamente 42, 44, 29 y 41. El prefijo auxiliar de p permite acortar el máximo por extremo. Sigue usándose la arista de m para pasar al otro extremo de esa consulta.

En la última fila se usa además la arista de l. Al suprimirla y conservar sus dos prefijos a plazo 30, la unión de los de a y p permanece alta, separada del de q y de todos los demás. El [control por preimágenes](control_cinco.py) comprueba esta necesidad para ese grafo modificado. Los mínimos formalizados corresponden al grafo completo.

## Cómo se excluyen todos los plazos menores

Formar la unión U de los tres prefijos de a, p y q hasta H−1. Se comprueban dos condiciones.

1. Todos los z de U satisfacen 12(z+1)>x.
2. U es disjunto de los prefijos hasta H−1 de cualquier extremo de un índice anterior distinto de l y del lado actual opuesto a a.

Para todo h<H, cada arista de un prefijo tiene ambos extremos dentro de U o ambos fuera. Ocurre lo mismo con las aristas de consultas anteriores, pues se incluyeron juntos p y q. Por tanto toda la componente de a permanece dentro de U. El otro lado actual está fuera y no hay corte dentro. U puede estar desconectado en un plazo corto.

Para comprobar la segunda condición se recorre el árbol inverso de cada z. Los padres posibles son 2z y, si z≡2 módulo 3, (2z−1)/3. Se reconocen ambos tipos de extremo por su resto y tamaño. Con d pasos restantes se puede descartar una rama si 2ᵈ(z+1)>3ᵈ(y+1), por la [cota de crecimiento](EntradaDirecta.lean). Todo sitio múltiplo de tres tiene sólo preimágenes múltiplos de tres, mientras que los extremos son 2 módulo 3. En Lean, al pasar de w a T(w) se reutiliza la comprobación de la rama de w. En Python se visitan por anchura los sitios de distancia mínima desde U.

## Reproducción

Desde esta carpeta, con D incluido en LEAN_PATH y los objetos de [GrafoAnteriores y EntradaDirecta](PLAZO_OCHO.md#reproducción) disponibles, ejecutar

    lean --version
    for f in RaicesGrafo CincoContactos TrioAislado MinimosCinco
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_cinco.py --indices 1221447 1505305 1583331 1629095 1913667

Las quince comprobaciones de prefijo se evalúan por separado con decide +kernel. La [salida](evidencia_cinco.txt) identifica los axiomas de los teoremas. El cierre de estos cinco casos deja abierta la cuestión de los demás índices. La [inducción simultánea](INDUCCION_AISLADAS.md) permite estudiar a la vez todos los que tienen dos contactos.
