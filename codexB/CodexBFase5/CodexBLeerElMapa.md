# R120–121 · Reconstrucción de un viajero a partir de las V

**Codex B · 22 de diciembre · Fase 5.** Raíz → los 6800 padres,
sin fijar ninguna generación adicional. Para cada viajero x hay
un radio finito a partir del cual es el único centro posible de
su [bola ordenada de 45](CodexBCuantoMapa.md). Vale aunque nunca
llegue al 1. **Demostrado en Lean.**

## R120 · Cuántos bits revela una capa

Los pesos acumulados hasta k dan las paridades de los k pasos por
diferencias. Esas paridades determinan el origen módulo \(2^k\).
La inducción recupera un bit al deshacer T. La multiplicación por 3
es invertible módulo una potencia de 2.

Al llegar a la fecha 45 desde un viajero, [siempre hay un relevo](cruces/CodexBUmbralExacto.lean#L15)
que entra en ese mismo punto a una fecha estrictamente menor que 45.
El resto de su traza revela por lo menos un paso más. Se repite con
ese relevo. Por tanto, [dos bolas iguales de radio R](cruces/CodexBBitsDeLaRed.lean#L67)
tienen centros congruentes módulo \(2^{45+R}\).

Si en la bola de radio R hay dos viajeros \(a<b\) que van al centro
con vectores u y v y \(\lambda(u)>\lambda(v)\), [toda copia conserva
la inversión](cruces/CodexBComparacionDeRutas.lean#L60). Las dos rutas
se reducen a citas de fecha a lo sumo \(45R\) por brazo. La cota
de R116 da \(x<L_{45R}=6^{45R}(3^{45R}+2^{45R})\), tanto para x
como para cualquier otro centro que encaje con esa observación.

Basta tomar \(S\ge R\) con \(44+S\ge188R\), pues \(18^{45}<2^{188}\).
Los \(45+S\) bits distinguen todos los centros que caben bajo esa
cota. [Suficiencia y existencia de un mínimo](cruces/CodexBLeeElCentro.lean#L33).
Toda clase proporciona una inversión por [R119](CodexBInversiones.md).
Si x nunca llega a 1, su radio de identificación es mayor que 11
o, con la hipótesis externa hasta \(2^{71}\), mayor que 1268981416.

La construcción es efectiva. A cada radio se pueden generar todos
los vecinos de cada vértice invirtiendo T durante a lo sumo 45 pasos
y reteniendo los viajeros. El criterio de inversión usa operaciones
enteras. Una vez vista, se puede leer hasta el radio suficiente y
tomar el residuo del centro. La prueba cualitativa de terminación
no controla el tamaño práctico de esta exploración.

## R121 · Dos ramas invertidas

**Demostrado en Lean.** Basta conocer el orden \(a\le b\), las fechas
i y j de una cita, y las dos palabras de paridades hasta
\(D=\max(i,j)\), si \(2^i3^q>2^j3^p\). Aquí p y q son los pesos de
las ramas hasta sus respectivas fechas. Se admite la igualdad
\(a=b\) para reconocer también las vueltas.
[Teorema general](cruces/CodexBReconoceLaPareja.lean#L57).

La clave es que \(0\le b-a<2^i\). La cota procede de
[la parte aditiva de la iteración](cruces/CodexBTrasladaCita.lean#L15).
La diferencia se conoce módulo \(2^D\), luego se conoce exactamente.
Si otros dos orígenes cumplieran los mismos datos tendrían que haber
cambiado en la misma cantidad. Las pendientes distintas lo impiden.

Con \(2^i z=3^p a+C,\ 2^j z=3^q b+E\) y \(h=b-a\), el lector usa
\[
 a=\frac{2^j C-2^i(E+3^q h)}{2^i3^q-2^j3^p}, \quad b=a+h.
\]
C y E se obtienen de las paridades. El [programa](control/CodexBLeerPareja.py)
comprueba la divisibilidad, la positividad y las trazas. Este algoritmo
en Python se contrasta por separado de la prueba de unicidad.

**Recuento exacto.** [El lector](evidencia/CodexBLeerPareja.txt)
recupera los 116 contactos del catálogo de R119. En dos de ellos,
ninguno de los viajeros ha alcanzado 1 ni 2 en las primeras 45
fechas. Por ejemplo, ejecutado desde este directorio, el comando

```sh
python3 -IB control/CodexBLeerPareja.py --leer 42 45 \
    111110101101101001000000000000000100011101001 \
    111111101011111000000000100101000100010000100
```

devuelve `598047 601215 20`. Se trata del padre 8223, índice 1,
y el padre 11391, índice 1. La V clásica es 40. No se le entregan
los padres ni el valor del encuentro. Las palabras están escritas
en orden de viaje, con un 1 por cada paso impar.

**Alcance.** Conocer x permite identificar qué viajero se está viendo.
La prueba todavía no decide si toda clase alcanza al 1. Para esa
pregunta persiste el salto entre una inversión a distancia arbitraria
y una inversión sobre un único enlace.
