# Ratón, Leonas, Cigarras y Vicuñas · Cuándo se conectan con uno todos los lados de altura 21

16 de diciembre de 2026 · C103, B94 y A93 · [Mismos mínimos](CONTROL_PERSISTENCIA.md) · [Lista de marcas](ENCUENTRO_MARCAS.md) · [Resultados](seguimiento_20261216.txt) · [Evidencia](evidencia_persistencia.txt)

## Cierre finito

Para T positivo con paso par a/2 e impar (3a+1)/2, aun después de 1, fijamos los 8 388 608 lados xₖ=9k+2 e yₖ=81k+20, 0≤k<2²². Se cuentan códigos, aunque dos lados representen el mismo número. Sea R(g) la red completa de índices menores que 2^(g+1) y fechas hasta ⌊6g/5⌋. Al variar g se mantienen fijos los lados cuya conexión se pregunta.

**40 es la primera altura que los conecta a todos con 1.** R(21) ya contiene 8 198 173 de ellos en esa componente. Hay 85 870 componentes más con mínimo elegido positivo y otras 20 350 sin elegido, estas últimas con 22 528 lados. Basta estudiar un representante de cada una porque todos los caminos antiguos persisten. A g=35 se han conectado todas salvo una. A g=39 los únicos dos lados aún fuera son 5849775 y 7504631. Son códigos de la misma componente inicial. El menor es elegido y todos los elegidos inferiores ya se conectan con 1. Por tanto tampoco tiene descenso a elegido menor a g=39, y sí a g=40.

Esto descarta incluso g=⌊1,9h⌋ como garantía para cada h≥13 en esta red, con el ejemplo h=21. No decide una afirmación para h suficientemente grande. Tampoco se ha demostrado que cada lado nuevo de R(40) esté conectado a 1.

## Última conexión de cada población inicial

| h | Altura final g | Último mínimo w | Una marca ausente a g−1 |
|---|---:|---:|---:|
| 13 | 23 | 18039 | 444241385 |
| 14 | 23 | 48775 | 675668897 |
| 15 | 25 | 91863 | 2262332561 |
| 16 | 28 | 190071 | 6926900489 |
| 17 | 28 | 504567 | 8284098113 |
| 18 | 31 | 881399 | 32188696385 |
| 19 | 33 | 1972983 | 5903608896665 |
| 20 | 35 | 2940079 | 8580050812865 |
| 21 | 40 | 5849775 | 249463951176689 |

Cada fila considera los elegidos mínimos que empezaron pendientes en [su propia franja](CONTROL_PERSISTENCIA.md). Para cada uno se busca la primera conexión con 1. El máximo es único en cada fila. Las distribuciones completas están en [seguimiento](seguimiento_20261216.txt). Las alturas de conexión pueden ser posteriores al primer descenso.

De los 528 iniciales de h=13 conservan su mínimo 262, 115, 56, 21, 11, 5, 3 y 1 a las ocho alturas siguientes. El último es 18039, de origen 730559. Su componente pasa de un lado a 369. A g=21 faltan cuatro marcas de su lista de 32. A g=22 sólo falta 444241385. El nuevo lado y₁₃₆₉₅₆₈₉ la visita en 14 pasos.

Para 5849775, de origen 236915867, la lista tiene 59 marcas. La mayor es 728381276390033. La última en activarse es otra, 249463951176689. Con L=2⁴⁰ falta incluso a H=48. Con L=2⁴¹ bastan 46 pasos por lado para activar toda la lista. El testigo directo es T¹²(155739116601083)=249463951176689, con índice derecho 1922705143223. La [comprobación en Lean](TestigosPersistencia.lean) cubre los dos testigos positivos y las llegadas de los orígenes a uno en 240 y 380 pasos. Las ausencias y los recuentos completos son externos.

## Cómo contrastar sin construir R(40)

Para cada marca c se invierten las bajadas. Desde b se generan 2b, el valor 2b+1 cuando F(b)≡3 módulo 4, (4b−1)/3 cuando b>1 y b≡1 módulo 3, y (3b+1)/2 cuando b es impar. Son exactamente los padres posibles. Para V se usa F(2b+1)=3F(b). Todas las marcas superan uno y las inversiones aumentan el valor. Con U₀=81(L−1)+20 y Uᵢ₊₁=⌊(3Uᵢ+1)/2⌋ se descartan los sitios mayores que U_H. No se descartan múltiplos de 3 en esta primera búsqueda.

En cada sitio posible se recorre el árbol inverso de T hasta H pasos. Un antepasado a tras i inversiones requiere a≤U_(H−i). Se admiten 2a y la inversa impar (2a−1)/3 si a≡2 módulo 3. En este segundo árbol se pueden excluir los múltiplos de 3 porque los lados son coprimos con 3 y T mantiene esa condición. Hay éxito al encontrar cualquier lado admitido, incluida la fecha cero. Agotar ambos recorridos prueba la ausencia a ese plazo.

[El primer programa](umbral_marcas.cpp) comienza en g=21 y aumenta g cuando falta una marca. Por monotonía las anteriores permanecen activas. [El segundo](contraste_marcas.cpp) invierte por capas, usa otro techo y comprueba directamente las listas completas a g y una ausencia a g−1. Ambos leen las cadenas del [selector común](control_persistencia.py). Las flechas activas del censo inicial se contrastan además con [el motor directo](marcas_persistencia.cpp) y las particiones por intersección de bajadas. No se generaron censos completos por encima de g=21.

El primer motor usa 64 bits hasta h=32 y 128 después. El segundo usa 128. Incluso 4·(81·2⁴⁹+21)·(3/2)⁵⁷ cabe en 128 bits. Las marcas leídas de esta muestra caben en 64. Un tope de cadena o altura agotado provoca error. [Python](control_extremos_alturas.py) vuelve a invertir con enteros arbitrarios los dos ejemplos extremos, contrasta la [visita positiva](VISITA_VEINTISIETE.md) y revisa las 248 588 hojas de 29 árboles con sus componentes. En este último recuento se exige inyectividad dentro de cada árbol.

## Series

Cada voto corresponde al mínimo elegido inicial w en la franja h. En las ocho primeras series el plazo guardado es H(h). En las otras dos es H(g) para la altura de consulta g.

| Serie con prefijo persistencia_ | Fórmula | Copa |
|---|---|---|
| plazo | menor a H+5 | menor que L a H+5 |
| base | menor que L a H+5 | conectado a 1 a H+5 |
| marcas | una marca ausente | conectado a 1 a H+5 |
| salida | una salida exterior | conectado a 1 a H+5 |
| ejes | descenso sólo ampliando L como ensayo | descenso sólo ampliando H como ensayo |
| junta | descenso conjunto | descenso en algún ensayo parcial |
| admision | alguna salida admitida al duplicar L | descenso conjunto |
| doble | una marca ausente | descenso conjunto |
| minimo | conserva w en R(g) | sigue fuera de la componente de 1 |
| llegada | primera conexión a g | ya conectado a g |

Los ensayos parciales se cruzan sin excluir el solape. Se usan h=13…20 para los cuatro cruces de la ampliación conjunta y 13…21 para el resto. La serie minimo termina en 21 y llegada va de h+1 a la última conexión de cada grupo.

## Reproducción

Desde la raíz del laboratorio, en directorios temporales. Se necesitan Python 3, un compilador C++17 con enteros de 128 bits y memoria para ambos motores por separado.

```sh
z=depuracion/zorro20261213
datos=$(mktemp -d)
salida=$(mktemp -d)
sh "$z/medir_persistencia.sh" "$datos" 13 21
sh "$z/resolver_persistencia.sh" "$datos" "$salida"
python3 -B "$z/control_extremos_alturas.py" "$datos"
cmp "$salida/cruce_persistencia_20261216.jsonl" "$z/cruce_persistencia_20261216.jsonl"
cmp "$salida/seguimiento_20261216.txt" "$z/seguimiento_20261216.txt"
```

La [evidencia](evidencia_persistencia.txt) incluye el orden Lean, las dependencias axiomáticas, las salidas de control y los resúmenes SHA-256. Se conservan programas y agregados. Las listas de millones de incidencias se regeneran en la carpeta temporal.

El nombre histórico [control_extremos.py](control_extremos.py) conserva la invocación de un argumento y remite a [control_extremos_alturas.py](control_extremos_alturas.py). La huella SHA-256 del programa original se mantiene con el nombre específico. Las pruebas MasaCono y UmbralPersistencia fueron ampliadas después para [la mitad nueva](MITAD_NUEVA.md).
