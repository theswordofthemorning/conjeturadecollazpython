# R76 · Las 95 clases que dejan un corte a plazo 44

Codex B · 22-12-2026 · [Dieciocho padres](CodexBDieciocho.md) · [Reglas locales](CodexBOmisiones.md)

**Demostrado en Lean.** Sea z un natural no divisible por 3. Ningún
viajero de W alcanza z en fechas 16 a 43 si y sólo si z pertenece
a una de [estas 95 clases](cruces/CodexBClasesCriticas.lean). Cada
par \((a,H)\) representa \(z\equiv a\bmod 3^H\). En ellas tampoco se
puede llegar en fechas 1 a 15. El único caso que queda por comprobar
antes de 44 es la fecha cero, es decir, si z ya pertenece a W.

Llamamos **crítico** al punto no divisible por 3 que ningún viajero
alcanza antes de 44. Equivale a satisfacer las dos pruebas siguientes.

1. Su residuo pertenece a la lista ternaria.
2. Su residuo módulo 589824 está fuera de los 6800 padres.

Todo punto crítico recibe al menos un viajero en la fecha 44 exacta.
El menor es 513801205. El encuentro de un viajero con otro en z
no alcanza por sí solo para pasar desde z hasta \(Tz\) dentro de la
red de 44.

## Qué se certificó

- **No hay llegadas de 16 a 43 en esas clases.** Partiendo de z,
  las preimágenes son \(2z\) y, cuando \(z\equiv2\bmod3\),
  \((2z-1)/3\). La segunda consume un trito conocido. Para excluir
  una llegada se prueba en cada nivel que la progresión restante
  es incompatible con todas las imágenes de W en fecha 16. Un
  resultado positivo del filtro por sí solo no certifica una llegada.
  [Filtro](cruces/CodexBFiltroDeOrigenes.lean),
  [inversión](cruces/CodexBInversionTernaria.lean) y
  [exclusiones](cruces/CodexBClasesCriticas.lean).
- **No falta ninguna clase.** Por [R75](CodexBDieciocho.md) todo
  punto que quede abierto debe estar en una de las 18 progresiones
  finales. Cada una se divide en tres hasta exhibir un visitante
  válido para todos los índices de la rama o identificar una de las
  clases excluidas. [Validez de la división](cruces/CodexBArbolDeClases.lean)
  y [árbol verificado](cruces/CodexBTriadas45.lean). El
  [segundo cálculo](control/CodexBClasesCriticas.py) vuelve a descubrir
  las hojas sin utilizar las 95 como criterio de parada.
- **Fechas 1 a 15.** La condición de pendiente de los prefijos de W
  basta para excluir las 95 clases. El certificado usa a lo sumo
  cinco tritos y vale también para la fecha 16.
  [Prueba](cruces/CodexBEntradaTemprana.lean), `evita` y `temprano`.
- **Caracterización y llegada.** [Teoremas finales](cruces/CodexBCortesCriticos.lean),
  `entre_fechas`, `positiva`, `criterio` y `origen`.

El mínimo se comprueba con la cota de `datos` y la exclusión del
[primer punto](cruces/CodexBPuntoCuarentaYCuatro.lean) de R71.

## Tamaño exacto

**Recuento exacto**, [salida comprobable](evidencia/CodexBClasesCriticas.txt).
Las clases son disjuntas. Tienen entre 21 y 29 tritos del **destino**.

| Tritos | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Clases | 4 | 9 | 23 | 20 | 12 | 9 | 9 | 7 | 2 |

La suma de \(3^{-H}\) es \(68873/3^{29}\). Todas las clases dan
7 módulo 9. Entre los 65536 residuos binarios en esa clase módulo 9,
1360 dan un viajero de W. Por el teorema chino del resto se conserva
la fracción \(64176/65536\). La densidad de puntos críticos entre
**todos los naturales** es por tanto

\[
 \frac{68873}{3^{29}}\frac{64176}{65536}
 =\frac{92083201}{93703341895520256}.
\]

Esta densidad describe lugares de corte en una red de fechas.
No mide cuántas órbitas visitan alguno de esos lugares, ni la
proporción de puntos que descienden o llegan a 1.

## Del destino al origen

Raíz → 6800 padres → 18 subfamilias a 28 bits en
[R75](CodexBDieciocho.md). Si una de ellas cumple
\(T^{44}w=g+3^h n\), una clase de destino \((a,H)\) compatible
impone \(n\equiv(a-g)/3^h\bmod 3^{H-h}\). Además se retiran los n
que producen un z en W. Eso requiere a lo sumo 16 bits más de n.
En total se usan hasta 44 bits y 13 tritos del índice en el padre.
La [necesidad de ese límite común](CodexBReservaMinima.md) corresponde
a elegir el mayor viajero posible por punto.

```sh
python3 -IB control/CodexBClasesCriticas.py
python3 -IB control/CodexBClasesCriticas.py --lean
```

La primera orden reconstruye el árbol, coteja la lista con Lean y
comprueba el texto del certificado y las fracciones. La segunda
imprime únicamente el módulo de las divisiones ternarias.
