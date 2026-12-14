# Gatas y Leonas · Diez huecos entre 260 887 834 350 palabras

[Empalmes](EMPALMES.md) · [Programa](control_permutaciones.py) · [Resultados](evidencia_permutaciones.txt) · [Conteos](permutaciones_20261213.jsonl) · [SQLite](VARIACIONES.md)

**Con las mismas piezas, el mismo plazo, la misma pendiente final y la misma caja mínima, el orden puede hacer fallar los dos controles.** En el primer tamaño donde sucede quedan exactamente diez palabras. Todas pierden primero el control inferior, después el superior.

## Una población con un mismo reloj

Usamos los pares positivos (n,n+1), n impar, y el atajo T de [Cajas](CAJAS.md). A tiempo i el lado con p impares tiene pendiente 3ᵖ/2ⁱ. Tras el primer paso y E,E,D se permutan libremente b letras U y 8b letras D y se sale por Z₇. Para 1≤b≤14 son las cantidades de la receta repartida. Cada palabra pesa lo mismo, fija una clase distinta módulo 2ᴴ y tiene H=255+485b. La fusión es la primera, equilibrada, sin 00 ni retorno previo. La caja (7,53207) no varía.

F pide pendiente del lado inicialmente impar ≥1 en todo prefijo. C pide pendientes de ambos lados ≤2²⁰ en todo prefijo. El límite de C aquí mide altura relativa por pendientes. En el [primer ensayo de cajas](CAJAS.md) C medía el tamaño del estado. Los dos controles actuales son indicadores por clase. Un hueco es el fallo de ambos, aunque las fechas de fallo difieran.

## Contar sin generar cada origen

A la salida de la letra t, con u letras U ya leídas, el nivel es W=W₀Rᵗ2ᵘ con R=3³⁴/2⁵⁴ y W₀=(3³⁹/2⁵⁸)²R. Las tres piezas iniciales intercambian las identidades tres veces. Para t impar el lado inicialmente impar entra en la posición local de menor peso y para t par en la de mayor peso. Las dos letras intercambian las identidades.

Tomar los extremos locales de cada letra y dividir por su multiplicador, 2R o R, para expresar las pendientes en unidades de W de **salida**. Los [extremos racionales](evidencia_permutaciones.txt) dan el mismo criterio para U y D.

| Control en ese tramo | Condición equivalente |
|---|---|
| F, t impar | W≥32R |
| F, t par | W≥6561/512 |
| C | W≤6144 |

E,E,D cumplen ambos, igual que la salida porque el producto total es el de la receta repartida. Desde el estado inicial (0,verdadero,verdadero) guardar para cada t la cantidad de palabras por (u,F acumulada,C acumulada). Añadir D o U, actualizar u y tomar la conjunción con los dos criterios. Se descartan prefijos que exceden las multiplicidades. La suma final se comprueba contra el binomial de 9b sobre b. Los dos primeros tamaños se cotejan además con las trayectorias completas de [Empalmes](EMPALMES.md).

| b | Palabras | F | C | Ambas | Ninguna |
|---:|---:|---:|---:|---:|---:|
| 4 | 58905 | 58550 | 58905 | 58550 | 0 |
| 6 | 25827165 | 24668020 | 25827137 | 24667992 | 0 |
| 8 | 11969016345 | 10750530045 | 11966518890 | 10748032590 | 0 |
| 9 | 260887834350 | 226212207300 | 260716084712 | 226040457672 | 10 |

F falla por primera vez en b=4, C en b=6, y la unión en b=9. La suma de fracciones supera 1,86 en b=9. Para recuperar los diez huecos hace falta medir la intersección con enteros.

## Otra derivación de los diez

Para b≤9 basta el rectángulo 0≤u≤9, 0≤d≤72, donde d cuenta D y t=u+d. Sustituir W₀(2R)ᵘRᵈ en los umbrales da esta tabla. El guion indica que no hay fallo en el intervalo.

| u | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Primer d que pierde F | 25 | 32 | 41 | 48 | 57 | 64 | — | — | — | — |
| Último d que pierde C | — | — | — | — | — | — | 2 | 10 | 18 | 26 |

Ambos conteos son crecientes a lo largo de una palabra. Una vez perdida C ya hay seis U, de modo que una primera pérdida de F es imposible después. Para perder F y luego C hay que llegar primero a u=0,d=25 y después a u=9,d≤26. Por eso b=9 es necesario y las posibilidades son exactamente

    D²⁵ Uʲ D U^(9−j) D⁴⁶,     0≤j≤9.

Con j=9 la D aislada precede a las últimas 46. Para j<9 la novena U llega con d=26. Ambas posibilidades pierden C.

El [control físico](control_permutaciones.py) reconstruye las diez clases con cada una de las tres salidas Z. En las treinta, el primer i con Tⁱ(n)<n es 1471. El primer i con algún sitio >2²⁰n es 1988 para j=9 y 2042 para los otros nueve. Las fechas se comprueban tanto para el representante mínimo como para el primer cruce de las pendientes. Esto las extiende a todos los levantamientos, pues las diferencias respecto de n y 2²⁰n son afines y el signo de cada pendiente relativa conserva el lado observado de la desigualdad hasta su primer cruce.

    python3 -B control_permutaciones.py --hasta 14

La clasificación de los diez usa una prueba escrita con comparaciones racionales finitas. Los catorce totales proceden de programación dinámica exacta. Ninguno de estos conteos es una estimación de la densidad de enteros que llegan a 1.
