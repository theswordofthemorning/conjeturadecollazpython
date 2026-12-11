# Vicuñas. Cuántas clases sobreviven a todos los alumnos a la vez

Se toma un solo candidato m≥2. Primero se exige que no descienda en 32 pasos, que no se reúna con (m∓1)/9 en ninguno de los dos relojes hasta 32 cuando esa raíz sea entera y que ninguna palabra de pendiente directa >1 con hasta nueve impares llegue desde un entero menor directamente a m. Los [censos originales](TACHADORES.md) dejaron 435 719 775 854 clases módulo 84 537 841 287 168.

Ahora cualquier entero menor puede alcanzar cualquiera de los primeros 33 valores de m si en su propio camino usa a lo sumo b impares. Los plazos de las dos trayectorias son distintos. Para cada b de la tabla se aplican **todas** las pruebas anteriores y la nueva al mismo candidato. Cada fila parte de las mismas 435 719 775 854 clases; las filas son acumulativas en b.

| Impares disponibles al alumno | Clases adicionales descartadas | Clases que sobreviven a todo | Fracción adicional descartada |
|---:|---:|---:|---:|
| 1 | 72 023 025 338 | 363 696 750 516 | 16,53 % |
| 2 | 74 516 337 214 | 361 203 438 640 | 17,10 % |
| 3 | 82 529 095 198 | 353 190 680 656 | 18,94 % |
| 4 | 110 267 819 464 | 325 451 956 390 | 25,31 % |
| 5 | 130 729 411 912 | 304 990 363 942 | 30,00 % |
| 6 | 147 164 118 420 | 288 555 657 434 | 33,77 % |
| 7 | 161 988 941 866 | 273 730 833 988 | 37,18 % |

Las cifras cuentan clases completas, incluido el primer representante m≥2. El [certificado de bordes](BORDES_ENCUENTROS.md) cubre cada b y t de la tabla. Sobrevivir significa que sigue faltando un certificado para ese candidato a ese presupuesto.

**Un adelanto en el primer paso del candidato.** Si el alumno puede gastar siete impares, hay dos clases en que se encuentran ya al primer paso de m y que pasan todo el inventario original. Son m≡273 o 1321 módulo 1458. Para m=273, ese primer paso lleva a 410. Desde 191 se llega por 287, 431, 647, 971, 1457, 2186, 1093, 1640, 820 y 410. El descenso de 273 ocurre al paso dos, a 205. En la segunda clase, 1321 llega a 1982 en uno y 927 llega allí en diez. Al aumentar m en 1458k y a en 1024k, los diez bits del alumno se conservan y el valor común aumenta en 2187k. Las dos progresiones dan 54 clases módulo 39 366. Con hasta seis impares del alumno la ganancia al paso uno sigue siendo cero. El ahorro se refiere al reloj del candidato; preparar el testigo requiere diez pasos en estas dos familias.

**Derivación.** El censo triangular libre no añade excepciones individuales ni clases hasta el paso 37, en ninguno de los signos. La criba directa deja 10 538 restos módulo 3⁹. Se agrupan por su residuo módulo 3ᵇ y se usa esa multiplicidad inicial en la [recurrencia por prefijos](ENCUENTROS_CON_MENORES.md). En la rama de b=1 hay un cotejo adicional: ninguno de los 10 538 restos es 2 mod 3, y toda palabra positiva superviviente empieza con un impar. Tras ese paso el resto de la imagen es siempre 2 mod 3 independientemente de la clase inicial. Por ello la cuenta es justamente la de los múltiplos de tres multiplicada por 10 538. Para b mayores se conserva el resto en cada paso, sin suponer independencia.

[Censo reproducible](censar_inventario_completo.py) · [Valores también a 6 y 37 pasos](evidencia_inventario_completo.txt). La igualdad con el inventario completo por este método usa el censo triangular hasta 37. En plazos posteriores hay que descontar los encuentros de las dos familias que se adelanten al descenso.

El [cruce con alumnos sincronizados](ALUMNOS_SINCRONOS.md) cuenta la ganancia respecto de este inventario y distingue las rampas ya cubiertas.
