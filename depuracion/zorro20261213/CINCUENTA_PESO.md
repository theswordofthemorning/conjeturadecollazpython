# Ratón, Leonas, Cigarras y Vicuñas · Apoyo en el residuo 50 y seis parejas pendientes

16 de diciembre de 2026 · C57, B48 y A47 · [Garantía uniforme](PESO_UNIFORME.md) · [Recorrido inverso](LEVANTAMIENTO_QUINCE.md) · [Evidencia](evidencia_peso.txt)

## Una familia infinita

Se usa T(n)=n/2 en pares positivos y (3n+1)/2 en impares positivos, continuando tras 1. Para k≥2²⁰ se escriben xₖ=9k+2, yₖ=81k+20, h=⌊log₂ k⌋ y H(k)=⌊6h/5⌋. El [apoyo por huellas](INDUCCION_HUELLAS.md) compara con xₗ e yₗ de todos los l<k al mismo plazo. La [regla de visita o corte](PESO_UNIFORME.md#qué-se-decide) usa un extremo anterior sin avanzar su reloj, o la desigualdad 2(z+1)≤xₖ.

**Para k=98 236 501+2⁶³t con t entero positivo, ambos lados tienen apoyo por huellas al plazo adaptativo. Hay infinitos t para los que ni la visita a un extremo menor ni el corte funcionan en ese plazo.** El exponente 63 es suficiente para las huellas. El menor exponente para la regla de visita o corte en esta base es 71. La [exclusión con 62 bits](VENTANAS_HUELLA.md) fija en 63 el mínimo para las huellas.

## El residuo 50

Sea z un valor **par** de un prefijo con z≡50 módulo 81 y 2z+1<yₖ. Entonces el lado de partida tiene apoyo. En efecto, 2z+1≡20 módulo 81 y por tanto 2z+1=yₗ con l<k. Para que el argumento funcione hay que verificar la operación permitida en la huella.

- Si z≡2 módulo 4, F(z)=z+1≡3 módulo 4. La [última operación](HUELLAS_PREFIJO.md#cadenas-decrecientes) admite 2z+1.
- Si z≡0 módulo 4, se baja dos veces por paridad y dos veces por la preimagen impar. Los valores sucesivos son z/2, z/4, (z−2)/6 y v=(z−5)/9. Las entradas de las dos preimágenes son 2 módulo 3. Se tiene v≡5 módulo 9. Como 9xₖ−2z es no negativo y congruente con 8 módulo 9, se obtiene 2(v+1)≤xₖ. El [corte por un único valor](HUELLAS_PREFIJO.md#corte-por-un-único-valor) produce desde v un extremo xₘ con m<k.

El segundo camino importa porque en ese caso F(z)≡1 módulo 4 y el salto a 2z+1 no está autorizado. [CincuentaPeso.cincuenta](CincuentaPeso.lean) demuestra el criterio para cualquier lado y todo plazo que incluya la fecha inicial.

## Aplicación al índice 98 236 501

En la fecha 62, los dos lados de la base valen 2 330 804 534 con pesos 40 y 38. Al desplazar el índice por 2⁶³t las paridades hasta esa fecha se conservan y la imagen común se vuelve

    z = 2 330 804 534 + 2·3⁴²t.

Es par y vale 50 módulo 81. Además 2z+1<yₖ por los términos constantes y por 4·3⁴²<81·2⁶³. Esto da apoyo en ambos lados desde el plazo 62 para todo t≥0. Para t positivo, h≥63 y H(k)≥75.

La base tiene parámetro a=2997 en la clase de quince. Para d=63, j=d−15=48, ante las dos continuaciones al menos una evita la señal. El [teorema de prolongación](PESO_UNIFORME.md#por-qué-un-fallo-produce-infinitos-índices) da desplazamientos arbitrariamente grandes sin visita ni corte. Esto prueba una diferencia entre los dos criterios en una misma familia infinita.

Por ejemplo, para t=128 el índice es 1 180 591 620 717 509 539 925. No hay visita ni corte en 84 pasos. La huella alcanza y del índice 691 636 079 448 629 500 297 desde el paso 62. [CincuentaPeso](CincuentaPeso.lean) certifica la familia y el ejemplo, incluido el fallo de la regla más corta.

## Las seis parejas pendientes

Se consideran todos los k≡30 805 módulo 32 768 con 2²⁰≤k<2²⁷. Como xₖ e yₖ se reúnen en 15, a partir del plazo 15 basta un contacto de cualquier lado con un índice menor. Los visitantes usan el plazo de k. Se cuenta una vez cada k, sin duplicar las dos orientaciones.

| h | H | Índices | Visita o corte hasta h | Visita o corte hasta H | Cubiertos por huellas en H | Pendientes |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 24 | 32 | 20 | 29 | 32 | 0 |
| 21 | 25 | 64 | 50 | 58 | 64 | 0 |
| 22 | 26 | 128 | 107 | 121 | 128 | 0 |
| 23 | 27 | 256 | 226 | 251 | 255 | 1 |
| 24 | 28 | 512 | 477 | 498 | 512 | 0 |
| 25 | 30 | 1024 | 964 | 1005 | 1023 | 1 |
| 26 | 31 | 2048 | 1960 | 2008 | 2044 | 4 |
| Total | | 4064 | 3804 | 3970 | 4058 | 6 |

Las huellas aportan 88 de los 94 índices que faltan a plazo H. En la población ampliada hasta h=32, de 262 112 índices se obtienen 256 675 por visita o corte hasta h y 258 839 hasta H. Esta última comparación usa los mismos orígenes en ambos plazos, con sus paridades efectivas incluso después de h. La clasificación exhaustiva por huellas se detiene en h=26.

### Plazos y exponentes

En la tabla, F es el **primer plazo de cobertura por huellas de la base**, I es la primera fecha de visita o corte en la órbita común y d es el **exponente mínimo para garantizar visita o corte en todo desplazamiento positivo por 2ᵈ**. Se distingue el tiempo de un origen concreto del período que controla a todos los desplazados. El destino del certificado tiene índice l<k y usa u pasos desde el lado indicado.

| k | H | F | Visitante | u | I | d |
|---:|---:|---:|---|---:|---:|---:|
| 12 253 269 | 27 | 40 | y de 3 540 909 | 0 | 43 | 42 |
| 64 125 013 | 30 | 45 | y de 7 817 611 | 0 | 49 | 48 |
| 77 363 285 | 31 | 53 | x de 25 493 847 | 0 | 60 | 60 |
| 98 236 501 | 31 | 46 | y de 57 550 729 | 0 | 72 | 71 |
| 119 863 381 | 31 | 42 | y de 65 757 552 | 2 | 60 | 60 |
| 132 839 509 | 31 | 44 | y de 32 389 471 | 0 | 48 | 47 |

Para los 4058 positivos al plazo propio se guarda un contacto. Para cada una de las seis excepciones se guarda un contacto en F y se excluyen los dos apoyos en F−1 con los [dos recorridos inversos](LEVANTAMIENTO_QUINCE.md#dos-comprobaciones-finitas). Por monotonía se excluye todo plazo anterior. En k=119 863 381 el valor común del certificado es 1 331 590 433. La huella lo alcanza y el visitante llega con dos pasos. No se está suponiendo que ambos relojes coincidan en un contacto con un índice anterior.

Los [4064 certificados](testigos_peso_20261216.txt) dan k, plazo, lado de k, l, lado de l, u y valor común, con 0 para x y 1 para y. Se buscan con [preimágenes](control_quince_doble.py), se verifican reconstruyendo la huella del lado indicado por recursión e iterando el visitante hacia delante. La ausencia de un testigo en esta búsqueda no serviría para excluir apoyo. Los dos recorridos inversos recorren precisamente los casos negativos.

[MinimosPeso](MinimosPeso.lean) comprueba las dos fronteras d y d−1 de cada fila mediante el criterio binario y certifica la monotonía en d. También prueba d=134 para el [índice de borde](LEVANTAMIENTO_QUINCE.md#un-solo-índice-descarta-los-exponentes-menores) 604 731 407 530 069. En esa base I=135. Para la regla completa de huellas se determinaron después [los seis mínimos](VENTANAS_HUELLA.md#resultado-y-alcance). Los datos de las franjas, las fechas F y la búsqueda de I son controles externos.

## Reproducción

Con D externo en LEAN_PATH y los objetos de [levantamientos](LEVANTAMIENTO_QUINCE.md#reproducción), ejecutar desde esta carpeta

    lean --version
    for f in SalidaLevantada FiltroPeso ClasePeso ContinuidadPeso UmbralPeso MinimosPeso CotaPeso CincuentaPeso
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    for f in bandas_levantamiento corte_levantamiento
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion "$f.cpp" -o "$D/$f" || exit 1
    done
    python3 -B control_peso.py "$D/bandas_levantamiento" "$D/corte_levantamiento" ramas_peso_20261216.txt testigos_peso_20261216.txt cruce_peso_20261216.jsonl

El [control de la clase](control_peso.py) verifica también el [recuento de las dos continuaciones](ramas_peso.py) y las [68 filas agregadas](cruce_peso_20261216.jsonl). Para generar de nuevo las tablas en archivos externos usar

    python3 -B control_peso.py "$D/bandas_levantamiento" "$D/corte_levantamiento" "$D/ramas" "$D/testigos" "$D/cruce" --generar
    cmp "$D/ramas" ramas_peso_20261216.txt
    cmp "$D/testigos" testigos_peso_20261216.txt
    cmp "$D/cruce" cruce_peso_20261216.jsonl

La [evidencia](evidencia_peso.txt) guarda versiones, axiomas, resultados, entradas de los recorridos inversos y huellas SHA-256. El estudio de las [ventanas del mínimo](VENTANAS_HUELLA.md#ventanas-para-el-mínimo) resuelve la frontera de 63 bits y deja abierto un criterio sistemático para las ramas libres.
