# Hasta dónde tiene que llegar el menor de la familia

[Mapa de las 96 familias](MAPA_FAMILIAS.md) · [Tabla de los 96 óptimos](evidencia_reloj_menor.txt) · [Prueba en Lean](RelojMenor.lean) · [Generador](reloj_menor.py) · [Lista que falta conectar](LISTA_FAMILIAS.md)

**Para reunir a un número que llega al 1 con un menor de su propia familia, basta que el menor camine hasta 68 pasos.** El mayor puede esperar todo lo necesario. Las familias 54 y 55 obligan a conceder los 68. Cada una de las otras 94 admite un límite menor.

## Qué se optimiza

Trabajamos sobre los positivos con T par n/2 e impar (3n+1)/2. En la familia Fᵣ(k)=r+96k, 1≤r≤96, llamamos Jᵣ al mínimo natural J para el cual vale

    Para todo k≥1, si Fᵣ(k) llega al 1, existen l<k e i,j≥0 tales que
    Tⁱ(Fᵣ(k)) = Tʲ(Fᵣ(l))     y     j≤J.

Los índices k,l cuentan miembros desde cero. Los relojes i,j cuentan pasos de T y son independientes. El condicional se prueba para cada entero sin presuponer la conjetura. Pedir la reunión para **todo** k≥1, omitiendo la condición, equivale a Collatz para cualquiera de las 96 filas. En efecto, por inducción fuerte cada miembro se une al primero. El [mapa](MAPA_FAMILIAS.md#los-96-visitantes-de-un-mismo-sitio) lleva de esa fila a todos los positivos. El sentido inverso se sigue de la propiedad probada de Jᵣ.

### Ejemplo con el 150

En la familia 54, el único menor del 150 es el 54. El recorrido del 150 hasta el ciclo es

    150 → 75 → 113 → 170 → 85 → 128 → 64 → 32 → 16 → 8 → 4 → 2 → 1.

La primera aparición de cualquiera de esos sitios desde 54 es el 8, en el paso 68. El 150 tarda 9. Todo miembro posterior que llegue al 1 pasa por 8 y puede usar al propio 150 como menor, con sólo 9 pasos de éste. Por tanto el par extremo decide el plazo de la fila entera. El caso de la 55 usa 151 y 55.

### Las diez filas de la base X

La tabla da, en cada fila, un mayor que fuerza el presupuesto, un menor que lo alcanza y el sitio donde se reúnen. El visitante menor debe pertenecer a la fila del mayor. La [base X](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base) también permite cambios de fila en su versión original.

| Fila | Jᵣ | Mayor | Menor | i | Sitio |
|---:|---:|---:|---:|---:|---:|
| 7 | 8 | 2503 | 7 | 40 | 8 |
| 15 | 9 | 3951 | 15 | 47 | 8 |
| 27 | 64 | 123 | 27 | 25 | 20 |
| 31 | 61 | 127 | 31 | 25 | 20 |
| 39 | 20 | 423 | 39 | 20 | 8 |
| 43 | 15 | 715 | 331 | 16 | 8 |
| 63 | 39 | 159 | 63 | 7 | 911 |
| 75 | 8 | 171 | 75 | 76 | 8 |
| 79 | 21 | 847 | 79 | 21 | 8 |
| 91 | 53 | 187 | 91 | 24 | 20 |

## Cómo se demuestran los mínimos

1. Si un entero mayor que 8 llega al 1, pasa por 8. Las únicas entradas positivas a 1, 2 y 4 bajo T son respectivamente 2, los valores 1 y 4, y 8. Antes de entrar por primera vez en {1,2,4}, ha de visitar 8. Lean lo prueba por inducción.
2. Para cada r, la última pareja de columnas de la [tabla](evidencia_reloj_menor.txt) da un representante Fᵣ(e) que llega a 8, 4, 2 o 1 en d≤Jᵣ pasos. Sirve a todos los miembros con índice k>e que alcancen 1. Para 1≤k≤e se verifica individualmente un testigo con j≤Jᵣ.
3. Para probar que ningún plazo inferior sirve, se comprueba que el mayor extremo Fᵣ(k) llega a 1 en t pasos. Hasta t+1 se ve toda su órbita, pues después de 1 sólo alternan 2 y 1. Para cada l<k la lista de pasos 0,…,Jᵣ−1 desde Fᵣ(l) es disjunta de esa órbita. Si Jᵣ=0 la lista es vacía.

La búsqueda en Python conserva por sitio el tiempo mínimo entre los menores incluidos. Se contrasta con otra implementación del paso. Lean comprueba ambas desigualdades para las 96 familias mediante datos regenerables. No depende de la corrección de la búsqueda ni del mapa de 35 para los óptimos. La equivalencia global sí utiliza la cobertura del mapa.

## Alcance de los relojes

Los **35 pasos** del mapa sirven para alcanzar desde cada fila un sitio unitario fijado de antemano, con libertad sobre el tamaño del visitante. Los **68 pasos** permiten exigir un visitante menor cuando el mayor llega al 1, eligiendo el sitio de reunión. Acotar el reloj del menor puede posponer la primera reunión. Incluso permitiendo tiempo ilimitado al menor, [ningún plazo fijo del mayor](VENTANA_FAMILIAS.md) consigue la reducción de toda la fila. La [lista pendiente](LISTA_FAMILIAS.md) conserva el límite 68 y deja abierta sólo la espera del mayor.

## Reproducción

Con los módulos del [mapa](MAPA_FAMILIAS.md#reproducción) en LEAN_PATH, en esta carpeta y con Lean 4.32.2.

```sh
lean -o "$LEAN_PATH/RelojMenor.olean" RelojMenor.lean
python3 -B reloj_menor.py --indices 80 --tope 600 --lean "$LEAN_PATH/Plazos.lean"
lean "$LEAN_PATH/Plazos.lean"
```

Los 96 resultados de la forma `Optimo r J` y la regla general de reducción a la lista tienen `#print axioms`. Aparecen propext, Classical.choice y Quot.sound. Los límites de 80 índices y 600 pasos se usan para buscar certificados y se exige completar todos ellos.
