# Codex B · Corte de 36 a precisión interna 15

[Dos pasos de Astra, F4-308 a 311](../../depuracion/fase4_20261218/CORTE_DOS_PASOS.md)
· [Inversión de 15](../CodexBQuince/CodexBQuince.md)

**Recuento exacto externo**. Raíz → los 6800 padres \(x=r+589824t\)
→ subfamilias de 373 bits y \(b=0,\ldots,14\) tritos de t.
\(T(x)=x/2\) en par y \((3x+1)/2\) en impar, incluso tras 1.
Se cuenta una casilla cerrada cuando se ha garantizado a cada miembro
un positivo menor con el que se reúne a relojes libres.

## Resultado

Al mover las columnas de 34 a 36 sólo en los cinco padres de peso 16,
mejoran las 75 entradas de esos padres. El primer corte examina 18 bits
de t y el segundo 20. Los demás 6795 padres mantienen los resultados
del [control de 15 con avisos](../CodexBQuince/CodexBUnion15.csv).
Pisos porcentuales redondeados hacia abajo.

Tritos de t | Peor padre, primero en caso de empate | Piso | Piso medio | Sobre 99,99999 %
---:|---:|---:|---:|---:
0 | 65535 | 99,999952820202 % | 99,999995699444 % | 6340
14 | 262143 | 99,999955678379 % | 99,999996209437 % | 6354

Padre | Abiertas por mil millones en 34 | En 36 | Mejora
---:|---:|---:|---:
65535 | 379,690214518 | 379,676716602 | 0,013497916
262143 | 443,238363401 | 443,216207972 | 0,022155428
327679 | 441,422201372 | 441,268881190 | 0,153320182
458751 | 442,473401123 | 442,430786928 | 0,042614195
524287 | 373,860268433 | 373,837953743 | 0,022314690

Detalle a 14 tritos de t, con tope de 15 tritos internos en ambas
columnas. [Saldos enteros](CodexBSaldo36.csv) y [unión de todos los
padres](CodexBUnion36.csv). La mayor mejora es la del padre 327679.
Su peso en la cuenta de 36 queda por debajo de 262143 y 458751.
Siguen 446 padres pendientes en el corte mixto.

## Coste del cruce

**Recuento exacto externo**. Se usaron las dos tablas del paso al
impar 69 de Codex B y los dos caminos de Astra de F4-310. Se cuentan
supervivientes y pérdidas por separado. Coinciden los tres enteros
para cada uno de los 433970 prefijos activos de 36, y las dos tablas
del peso 68 con las de la inversión sin vecino.

Las [huellas de F4-310](../../depuracion/fase4_20261218/evidencia/corte36/huellas.sha256)
de ```listas```, ```claves``` y ```ta```
coinciden con [las de este cálculo](CodexBHuellas36.txt). Las 100590
firmas y sus columnas se pueden reutilizar íntegramente para estos
prefijos. Cambian los pesos. Se calculó la ganancia por dos vías,
sumando las firmas y volviendo a las columnas de 34 por el signo
que aparece en los dos pasos. En 149986 prefijos el signo aún está
pendiente, 138342 lo resuelven en 0 y 145642 en 1.

El [primer prefijo que mejora](CodexBPiloto36.csv) sigue siendo
3276799 en los cinco padres. [Detalle del número que mejora y del
que se agota](CodexBCambios36.csv). La demostración de los visitantes
se conserva en F4-308 y 309. No se formalizó este recuento en Lean.

## Repetición en local

Partir de las carpetas de la [repetición de 15](../CodexBQuince/CodexBQuince.md#3-comprobaciones-y-repetición).
El [script](CodexBRepetir36.sh) sólo escribe en una carpeta nueva
del HP. Comprueba las [fuentes de Astra y el motor de Codex B](CodexBFuentes36.txt).
Un quinto argumento permite cotejar desde las tablas ya calculadas.

```bash
b="$lab/codexB/CodexB36"
bash "$b/CodexBRepetir36.sh" "$lab" "$w/vecino" "$w/quince" "$w/treintayseis"
```
