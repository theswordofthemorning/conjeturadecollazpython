# Gatas, Ratón y Leonas · Reunión efectiva con un coste relativo sin cota

17 de diciembre de 2026 · C236, B227 y A226 · [Vecinos](VECINAS_LAZO.md) · [Bandas](TECHO_LAZO.md) · [Evidencia](evidencia_vecinas_lazo.txt)

En las tres progresiones de [Vecinos](VECINAS_LAZO.md), s=4q−1, H(s)=6q−1 es el menor techo para conectar s con algún positivo menor en la red P,D,R,V. J(q) es el menor techo que conecta s−1 con s. Usar T en los positivos con división por dos incorporada en el paso impar. La fecha cero es el origen.

**En cada progresión, para todo Y suficientemente grande hay un q en [Y,2Y) con reunión síncrona de igual peso y J(q) de orden Y^log₂3.** El cociente J/H no está acotado ni siquiera entre los pares cuya reunión se demuestra. Hay también una progresión con J=H.

## Dos fuentes distintas

Tomar a≡4 mod 12, q=(64a−7)/3 en una de las tres filas, u=8a−1 y escribir a=2ʳv con v impar, z=3ʳv. Suponer z≡1 mod 4. Entonces

    H(s)=128a−15,     J(q)≥2z−1.

Fijar M≥H(s). [DobleLazo.cinco](DobleLazo.lean) conecta s−1 con u y s con 9u+1 bajo M. Por la izquierda se usa P,D,P,P y por la derecha R inversa y dos D. En la derecha seguir con tres P y dos R,

    9u+1 → 9a−1 → 6a−1 → 4a−1.

Para x+1=2ʲw con w impar escribir F(x)=3ʲw. V lleva 4a−1 a 2a−1 porque F(4a−1)=9z≡1 mod 4. Los extremos reducidos 8a−1 y 2a−1 son 7 mod 12, con F igual a 27z y 3z respectivamente. Son dos terminales distintos. Si M<2z−1, satisfacen ambos 3M+3<2F y son [fuentes cerradas](MinimosTecho.lean). [TechoTerminal.distinta](TechoTerminal.lean) impide que estén juntos. Para M<H(s) basta la definición de H.

En cambio, si a=36i+19 entonces q=768i+403≡19 mod 24. Ahora F(8a−1)=27a≡1 mod 4 y V conecta directamente u con 4a−1. Ya a techo H se completa el camino. [DobleLazo.rapida](DobleLazo.lean) certifica J=H en toda esta clase.

## Primera fecha síncrona

Sea a=64ᵏv, k≥1, v impar y z=729ᵏv=256b+49. Elegir a en uno de los restos de la tabla de abajo. A fecha 5 se está en u,9u+1. A fecha 8, en 27a−1,9a−1. Siguen 6k pasos impares comunes que conducen a 27z−1,9z−1. Los ocho pasos finales se leen así.

| Pasos adicionales | Izquierda | Derecha |
|---:|---:|---:|
| 0 | 6912b+1322 | 2304b+440 |
| 1 | 3456b+661 | 1152b+220 |
| 2 | 5184b+992 | 576b+110 |
| 3 | 2592b+496 | 288b+55 |
| 4 | 1296b+248 | 432b+83 |
| 5 | 648b+124 | 648b+125 |
| 6 | 324b+62 | 972b+188 |
| 7 | 162b+31 | 486b+94 |
| 8 | 243b+47 | 243b+47 |

A la fecha anterior difieren, así que **6k+16 es la primera igualdad simultánea**. Los pesos hasta la fecha 8 son 4 y 3 y los de la tabla 2 y 3, en total 6k+6 por lado. Puede haber encuentros con relojes distintos antes. El tramo inicial no supera 9q−1 hasta la fecha 5. Después las rachas impares son crecientes y el tramo final no supera 27z−1. Las aristas de T caben en la red cuando caben sus dos extremos, luego

    2z−1 ≤ J(q) ≤ max(9q−1,27z−1).

[ReunionLazo.fecha](ReunionLazo.lean) formaliza la primera fecha y el sitio para los parámetros indicados. Para v=1 y k=32j+26, 729ᵏ≡49 mod 256. [ReunionLazo.familia](ReunionLazo.lean) certifica conjuntamente la clase 19 mod 24, la primera fecha y la cota inferior para todo j≥0. El peso, la cota superior y la extensión siguiente son escritos.

## Escalas y frecuencia de los encuentros caros

| a mod 108 | q mod 72 | v de ejemplo para k=2 |
|---:|---:|---:|
| 4 | 11 | 5953 |
| 40 | 59 | 1345 |
| 28 | 19 | 577 |

Fijar fila y k. Resolver 64ᵏv≡a₀ mod 27 y 729ᵏv≡49 mod 256. Ambas bases son unidades en el módulo correspondiente. La primera congruencia y 4∣64ᵏ recuperan el resto a₀ mod 108. Se obtiene una clase de v módulo 6912, luego una progresión de q de paso 147456·64ᵏ. Su primer término positivo es menor que el paso.

Elegir el mayor k≥1 con 147456·64ᵏ≤Y. En [Y,2Y) cabe un término. Aquí 64ᵏ es de orden Y y v está acotado por una constante absoluta. Por tanto z es de orden Y^log₂3. Las dos cotas de J prueban el resultado inicial. En particular, todo múltiplo fijo de H deja fuera una fracción positiva de pares con encuentro demostrado. Basta fijar primero k con (729/64)ᵏ>128 veces ese múltiplo y después variar v. Más precisamente, para L≥1, tomando el menor k con esa propiedad se obtienen al menos

    Y/(147456·64ᵏ) − 1

pares de cada fila en [Y,2Y) con L H<J<∞. Como 64ᵏ≤64(128L)^log_(3/2)2, la cuenta es al menos una constante positiva por Y/L^log_(3/2)2 menos uno. La [cota por mínimos](TECHO_LAZO.md) cuenta también reuniones aún desconocidas.

## Dos pares medidos con sus dos relojes

| Vecinos | H | J | Primer sitio compartido | Relojes izquierdo y derecho | Visita derecha que da J |
|---|---:|---:|---:|---|---|
| 134378 y 134379 | 201569 | 827370449 | 20 | 43 y 157 | 930791756 en fecha 76 |
| 35999210 y 35999211 | 53998817 | 2101489777601 | 8 | 76 y 260 | 2364175999802 en fecha 68 |

El primer sitio compartido se toma siguiendo la órbita izquierda hasta tocar la derecha. Los dos pares llegan a 1 en la muestra. Aquí se comparan relojes libres, diferentes de la primera fecha simultánea de la familia anterior.

## Verificación y límites

El [control independiente](control_vecinas_lazo.py) opera con afines en 0 y 1, divide las clases hasta cubrirlas y reconstruye la red por uniones sucesivas. En los ejemplos que llegan a 1 obtiene J con el [detector](DETECTOR_TECHO.md). Desde fecha 2 recoge los precios 24n+17 de las visitas a 27n+20 y quita el sufijo común de ambas listas. Si un precio aparece en las dos, desde esa visita el futuro es idéntico. Ninguna marca se repite en una órbita que llega a 1. Los prefijos restantes son disjuntos. El máximo entre s y sus precios es J, pues por debajo quedan primeras marcas exteriores distintas y al alcanzarlo queda sólo la cola común. No se presupone llegada universal a 1. Para las 192 pruebas de la tabla se para en la primera igualdad sin exigir llegada a 1.

Desde esta carpeta, con D un directorio temporal vacío y Lean 4.32.2,

    python3 -B preparar_relevo.py --salida "$D/lean" ReunionLazo
    python3 -B tablas_lazos.py --buscar --destino "$D/repetida.lean"
    cmp "$D/repetida.lean" "$D/lean/TablasLazos.lean"
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
    python3 -B control_vecinas_lazo.py --techo 1200000 --bandas 32 128 512 2048 8192 32768 --casos 64 --plazo 4096 --ejemplos 33595 8999803

La [evidencia](evidencia_vecinas_lazo.txt) recoge los axiomas y el contraste. Queda abierta la finitud de J en toda una fila. La construcción de encuentros caros no demuestra que baste estudiar sólo esas progresiones internas.
