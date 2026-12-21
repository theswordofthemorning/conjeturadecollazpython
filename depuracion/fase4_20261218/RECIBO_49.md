# Leonas y Vicuñas · Qué se puede descontar en 49

[Balance de partida](QUINCE_INTERNA.md) ·
[Dos lecturas en 36](../../codexB/CodexBIntermedia/CodexBIntermedia.md) ·
[Lectura prolongada desde 23](../../codexB/CodexBPlena/CodexBPlena.md) ·
[División de Codex B](../../codexB/CodexB49/CodexB49.md)

## F4-332. Cotas sobre los mismos conjuntos

En los 6800 padres \(x=r+589824t,\ t\ge0\), el mapa divide los
pares por dos y lleva el impar a \((3x+1)/2\), incluso tras 1.
Se busca para cada x un \(0<y<x\) con \(T^jx=T^dy\), a
fechas libres. Cada casilla fija t módulo \(N_b=2^{373}3^b\).
Una casilla sin garantía podría contener un x que incumpla el
objetivo. Para acotar cuántas pueden incumplirlo basta exigir que
sobrevivan a **todas** las pruebas válidas.

Para los cinco de peso 16 Codex B considera dos pruebas, una con
quince tritos de trabajo desde 16 y otra con el vecino. Si sus
cuentas por signo son \(l_i,r_i\) y totales \(d_i\), las cotas
comunes son
\[
  l=\min_i l_i,\qquad r=\min_i r_i,\qquad d=\min(d_1,d_2,l+r).
\]
La última suma es suficiente porque el mismo x aporta el mismo
signo verdadero. Se conservan los signos aún posibles. Si el
signo ya se conoce basta acotar la intersección de los totales.
B formalizó la [desigualdad de conjuntos](../../codexB/CodexBIntermedia/CodexBInterseccion.lean).
Con las columnas de [F4-310](CORTE_DOS_PASOS.md) se puede tomar el
mínimo en 36, o en cada parte de la partición de 13 bits antes
de volver a sumar. Esto último mejora el total en 242240 de
433970 prefijos, según las dos lecturas de B con tabla común.

En cada uno de los 75 pares padre y nivel gana primero la cota
de 36 sobre F4-331 y luego la de 49. En 262143 con catorce tritos
la cota desciende de 442,999631913 a 442,932223433 por mil
millones entre estas dos lecturas. Se conserva la mejor cota.
Los descuentos que obtuvimos por avisos hasta 47 pueden tocar
las mismas casillas. **No se suman.** Una cota a nivel b también
da tres veces esa cota en \(b+1\).

### Saldos y alcance

B prolongó además la lectura de quince en los otros 6795 padres.
Se reciben los [enteros de los cinco](../../codexB/CodexB49/CodexBSaldo49.csv),
los [cuatro cruces](../../codexB/CodexBPlena/CodexBCruces.csv),
las [21 cotas próximas](../../codexB/CodexBPlena/CodexBCercanos.csv)
y la [suma por nivel](../../codexB/CodexB49/CodexBUnion49.csv).
La media equipondera padres. Los porcentajes se truncan por abajo.

| b | Primer peor | Piso del peor en % | Piso medio de B en % | Sobre 99,99999 % |
|--:|--:|--:|--:|--:|
| 0 | 65535 | 99,999952850457 | 99,999995714406 | 6340 |
| 12 y 13 | 262143 | 99,999955602868 | 99,999996212394 | 6354 |
| 14 | 262143 | 99,999955706777 | 99,999996222640 | 6354 |

[Balance entero](evidencia/recibo49/balance.csv) ·
[Elección en los cinco](evidencia/recibo49/eleccion.csv) ·
[25 ajustes individuales](evidencia/recibo49/ajustes.csv).

En 12 y 13 F4-331 ya había pasado 288303. La novedad frente a
F4-331 es 336039. Con los 100 enteros compartidos, las otras
cotas de F4-331 y el paso de nivel, se comprueban el máximo y
el número indicado de padres en los quince niveles. Para la
media se usa directamente la suma de B, más fuerte que la de
esta sustitución parcial. El detalle de las 102000 cotas de B
no interviene en el control local. Son recuentos exactos externos
que producen **cotas**. Quedan sin identificar las intersecciones
exactas y sigue en vigor [la barrera de reloj](LIMITE_RELOJ.md).

### Control local

Desde esta carpeta con la salida `quince` de F4-331 y destino nuevo.

```bash
bash control/comprobarRecibo49.sh "$w/quince" "$w/mixta49"
```

[Recepción](control/recibir49.py) coteja las seis
[huellas](evidencia/recibo49/fuentesB.sha256) con las comunicadas por B.
[Elección](control/absorberCota.py) y [control](control/comprobarRecibo49.sh)
usan únicamente las filas publicadas y los saldos de F4-331.
