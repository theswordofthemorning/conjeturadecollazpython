# Codex B · Precisión interna 14 en los 6800 padres

Raíz → padre \(x=r+589824t\) → subfamilias por 373 bits y
\(b=0,\ldots,14\) tritos de t. **Recuento exacto externo**.
Comparo con [F4-307](../../depuracion/fase4_20261218/CASAS_TRITOS.md).
Cada casilla tiene infinitos t. Una casilla abierta es una casilla
sin certificación por el procedimiento usado.

Peso inicial | Corte de columnas | Saldo usado
---|---|---
16 | 34, 18 bits bajo el padre | [Vecino y precisión 14](CodexBPrecision.md)
Resto | 23, 7 bits bajo el padre | F4-307 con el mismo aumento de precisión

Con el máximo interno 13 recupero exactamente las
[huellas de Astra](../../depuracion/fase4_20261218/evidencia/casas/huellas.sha256).
Con 14 mejoran los 6800 padres a nivel 0 y a nivel 14.
La proporción mínima garantizada supera el 99,999952774125 % y
el 99,999955633213 % respectivamente. Pasan del objetivo 6340 y
6350 padres. El nuevo es [176379](CodexB176379.md). En los cinco
padres de peso 16, los 75 saldos de este cálculo son estrictamente
menores que [los de F4-311 en 36](../../depuracion/fase4_20261218/evidencia/corte36/saldo.csv).
Combinar las dos mejoras requeriría volver a cruzar sus datos.
[Resumen](CodexBTodos14.txt) y [quince niveles](CodexBUnion14.csv).

## Control

El [reparto](CodexBPrefijos.py) y el [contraste](CodexBRepaso.cpp)
adaptan los dos recorridos de Astra en F4-307. Se separan todas las
consultas posteriores a 68, aunque haya respuestas de otra precisión.
Para acelerar la primera vía se [tabula](CodexBGanancia.cpp) por
resto físico y se [sustituye](CodexBAcelera.py) la llamada recursiva.
Cada primer impar inverso tras l pasos sólo puede contribuir si
\(4961l<7863k\), pues el peso total no supera k. Su continuación
admite a lo sumo \(k-1\) impares. La segunda vía emplea las palabras
inversas de Astra. La justificación de los umbrales está en
[la nota de precisión](CodexBPrecision.md).

Hay 99617 consultas hasta 68 en cada recorrido. Por encima quedan
[146 con 13](CodexBAltas13.txt) y [137 con 14](CodexBAltas14.txt).
Para las segundas se repitieron las dos inversiones completas con
las consultas activadas. Coincidieron las respuestas, la tabla de 68
y la frontera del impar 69. Se mantienen los mismos 97399 prefijos
activos en 23, las 72652 ternas y los cinco descuentos parciales.
Se comparan las columnas por los dos métodos de F4-307.

[La suma](CodexBUnir.py) cruza prefijo por prefijo. Con \(u,l,r\)
binarios, y \(c,d,e\) columnas que dejan abierta cada alternativa y
su intersección, se comprueba
\[
   (u-l)c+(u-r)d+(l+r-u)(c+d-e)
    = ue+r(c-e)+l(d-e).
\]
Para los descuentos parciales se usan las columnas restringidas
de F4-307. Se coteja también con la suma por ternas de Astra,
manteniendo aparte las 75 entradas que esa suma hereda sin cambio.
[Huellas de las entradas y resultados](CodexBHuellasTodos.txt).

## Repetición

A continuación de [los controles de cinco padres](CodexBPrecision.md#5-reproducción-en-un-directorio-del-hp),
con el mismo entorno en el HP. El [programa](CodexBRepetirTodos.sh)
acepta un quinto argumento opcional `completas` para reconstruir las
respuestas altas y cotejarlas con las guardadas.

```bash
bash "$d/CodexBRepetirTodos.sh" "$lab" "$w/vecino" "$w/cinco" "$w/todos"
```

La siguiente cuenta usa además [los avisos iniciales](../CodexBInicial/CodexBInicial.md).
