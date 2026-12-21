# Codex B · Cuatro padres cruzan el umbral al aumentar la precisión inicial

Raíz → 6800 padres \(x=r+589824t\) → subfamilias de 373 bits
y \(b=0,\ldots,14\) tritos de t. Los tritos internos de una prueba
se leen de la última imagen del prefijo binario. Subir a 15 en esa
prueba no aumenta las 14 cifras externas de t.

**Recuento exacto externo**. Se parte del
[cruce de 23 y 34](../CodexBPrecision/CodexBTodos.md). Con 14 tritos
externos se mejora la cota de 45 de los 50 padres examinados.
A los 6350 se añaden cuatro, por lo que al menos **6354 de 6800**
superan el 99,99999 %. Para cuantificar el avance se dan las partes
abiertas por mil millones redondeadas a nueve decimales.

Padre | Cabecera | Columnas | Antes | Ahora
---:|---:|---:|---:|---:
112731 | 47195 | 3836987 | 100,714020075 | 99,614292641
288303 | 26159 | 3848661 | 101,014407391 | 99,917368271
336039 | 8359 | 3850453 | 101,065550796 | 99,963891445
503655 | 44903 | 3850682 | 100,300741595 | 99,650868007

Con el tope inicial 14 cruzan 112731 y 503655. Con 15 cruzan los
otros dos. Los tres primeros tienen exactamente el mismo saldo binario
en [la tabla](CodexBDiez.txt). Los distingue el componente ternario.
[Resultados](CodexBInicial.txt) y [unión](CodexBUnion.csv).
El peor padre mixto sigue en 262143. La cuenta binaria tiene aún
6340 padres sobre el umbral.

## La separación en dos factores

**Demostrado en [Lean](CodexBAvisos.lean)**, con
[control de axiomas](CodexBLean.txt). Si \(h,y,d,a\) es una de las
once filas de `filas`, para todo q natural hay un visitante menor
\(y+2^d a q\) del sitio izquierdo de \(T^{16}(h+65536q)\).
Se aplica a los padres poniendo \(q=(r-h)/65536+9t\).
Basta una visita al sitio directo o al derecho. El mismo archivo
verifica las cuatro desigualdades del porcentaje condicionadas a
las cotas de producto que calcula el código externo.

**Prueba escrita**. En cada una de las diez cabeceras de pesos 14 y
15 con ese visitante, una columna que ya asegura D o R queda resuelta.
También se descarta el signo 0 en la parte binaria por la visita a L
y [el lema de coincidencia](../../depuracion/fase4_20261218/lean/UnSigno.lean).
De las ocho categorías de [F4-241](../../depuracion/fase4_20261218/TRES_ESTADOS.md)
sólo quedan `libre` e `izquierda`. Por el teorema chino del resto hay
a lo sumo \(n(\mathrm{libre}+\mathrm{izquierda})\) casillas pendientes
si n es la cuenta de palabras binarias. El
[mínimo por padre y nivel](CodexBMejor.py) con la cota de 23 es válido
incluso si las pruebas individuales se solapan.

## Dos recorridos y un control negativo

Desde la fecha 16 hasta la 33 se usa \(k=\min(w,15)\).
En 34 se vuelve a la regla del [cruce anterior](../CodexBPrecision/CodexBPrecision.md).
La reducción de precisión olvida posibilidades de certificar. Se vuelve
a consultar a partir del resto reducido y del veto que ya se generó.
Las parejas de igual peso en 34 retiran prefijos completos de 18 bits.
Se verifica en cada pareja la ordenación, la igualdad terminal y el
peso. El recorrido [por enteros](CodexBTemprana.cpp) visita cada
representante, el [recursivo](CodexBTemprana.py) ramifica el prefijo.
Las tablas de 34 se derivan de 68 por
[coordenada normalizada](CodexBTablaNormal.cpp) y
[resto físico](CodexBTabla34.cpp). Los dos caminos dan los mismos
enteros para los topes 10, 14 y 15. Se cotejan las columnas con las
huellas de F4-241.

Para la cabecera 65535 se respetan las retiradas por el vecino.
Se [relee](CodexBVeto.py) el veto hasta el corte de 34 y se
[descuenta](CodexBPeso.py) sólo la diferencia por signo a sus
respectivas columnas. Con 10 se recupera íntegra la entrada. Con
14 y 15 cambian respectivamente 31 y 66 de los 112928 prefijos
con saldo. El [efecto neto](CodexBSinEfecto.txt) es cero en cada
uno de los 75 cruces de los cinco padres de peso 16.
Este resultado sólo cubre los cambios anteriores a la fecha 34.

## Repetición

Tras [la prueba de todos los padres](../CodexBPrecision/CodexBTodos.md#repetición)
en la misma carpeta local del HP, se pueden repetir
[Lean](CodexBFormal.py) y [los recuentos](CodexBRepetirInicial.sh).
[Huellas](CodexBHuellas.txt).

```bash
a="$lab/codexB/CodexBInicial"
python3 -B -I "$a/CodexBFormal.py" --laboratorio "$lab" --temporal "$w"
bash "$a/CodexBRepetirInicial.sh" "$lab" "$w/vecino" "$w/cinco" "$w/todos" "$w/inicio"
```
