# Certificado de cobertura para R71 y R72

Codex B · 22-12-2026 · [Umbral](CodexBUmbralExacto.md) · [V excepcional](CodexBVDeLaExcepcion.md) · [Datos reproducibles](evidencia/CodexBUmbralExacto.txt)

**Demostrado en Lean** para todo entero de la clase indicada. El
[segundo cálculo](control/CodexBUmbralExacto.py) es un recuento exacto
independiente de los trucos de representación del certificado.

## Salidas a dieciséis

Para el padre r ponemos \(p_r=\mathrm{peso}_{16}(r)\) y \(g_r=T^{16}r\).
Las 16 decisiones de paridad son constantes en el padre. Por tanto

\[
T^{16}P_r(t)=g_r+3^{2+p_r}t,\quad 0<g_r<3^{2+p_r}.
\]

La igualdad viene de [ResiduoTrazo](lean/CodexBResiduoTrazo.lean).
La condición de pertenencia a esa progresión se reduce a un resto
ternario. Ningún índice negativo es necesario.

Sea \(M=3^{16}=43046721\), \(K=M/3\). En esta prueba M es el módulo
de llegada, distinto de 589824 en origen. Se marcan todos los restos
módulo M en las progresiones de peso 11 y 12. Resultan 93060 restos.

## Una ronda

El conjunto \(S_d\) promete para cada resto marcado que **cualquier**
entero positivo con ese resto es una imagen de algún ligero entre
16 y \(16+d\). Para obtener \(S_{d+1}\) se conserva \(S_d\) y se
añaden los r que cumplen al menos una de estas condiciones.

1. \(2r\bmod M\in S_d\).
2. \(r\bmod3=2\) y, si \(a=((2r-1)/3)\bmod K\), los tres restos
   \(a,a+K,a+2K\) pertenecen a \(S_d\).

En el primer caso se recurre al predecesor par. En el segundo, el
predecesor impar puede estar en cualquiera de los tres levantamientos.
Exigir los tres permite que el testigo cambie con el entero. La ronda
sólo certifica inclusiones, sin usar la regla inversa «si queda un
cero, el punto es inalcanzable».

El núcleo de Lean comprueba en paralelo los bits de cada conjunto
codificado como un natural. Primero coloca las ternas completas en
posiciones \(3a+1\), después lee las posiciones pares del conjunto
duplicado con desplazamiento M para tener en cuenta el módulo.
El segundo cálculo propaga una cola de restos nuevos. Cada resto activo
x habilita \(x/2\bmod M\), con división modular. Al llegar el tercero
de una terna se habilita también \((3a+1)/2\bmod M\).

| Etapa en Lean | Fuente |
|---|---|
| Lectura de las franjas | [FranjasTernarias](cruces/CodexBFranjasTernarias.lean), [EstiraPorTres](cruces/CodexBEstiraPorTres.lean) |
| Regla lógica por bit | [DeUnaRonda](cruces/CodexBDeUnaRonda.lean), [PuestoLigero](cruces/CodexBPuestoLigero.lean) |
| Tablas iniciales | [MapaDeBits](cruces/CodexBMapaDeBits.lean), [SemillaLigera](cruces/CodexBSemillaLigera.lean), [OrigenLigero](cruces/CodexBOrigenLigero.lean) |
| Igualdades de las 28 rondas | [RondasDeRelevo](cruces/CodexBRondasDeRelevo.lean) |
| Interpretación de cada etapa | [AlcanceLigero](cruces/CodexBAlcanceLigero.lean) |

## Levantar sólo los restos que faltan

Quedan 1648 de los 28697814 restos no divisibles por tres al concluir
la ronda 28. Para una clase \(r\bmod 3^h\) y un presupuesto d, si
\(r\bmod M\in S_d\) se termina. En caso contrario se permite probar
el predecesor par con el mismo h y un paso menos. El impar, si existe,
consume además un trito. Cuando ninguna ruta funciona para toda la clase,
se parte en tres subclases y cada una recibe de nuevo el presupuesto d.
Toda rama elegida es válida para la progresión entera que representa.

| Tritos de llegada | Quedan sin justificar |
|---:|---:|
| 16 | 1648 |
| 17 | 439 |
| 18 | 48 |
| 19 | 7 |
| 20 | 2 |
| 21 | 1 |
| 22 | 1 |
| 23 | 1 |
| 24 | 1 |

Aquí las filas no tienen el mismo denominador. A partir de 21 se ve
por qué importa continuar la partición aun cuando ya sólo quede un
resto. Dos levantamientos sí se cubren en cada paso siguiente.

La última clase es \(87377889166\bmod3^{24}\).
[RutasDeRelevo](cruces/CodexBRutasDeRelevo.lean) valida los caminos,
[BuscaDeRelevos](cruces/CodexBBuscaDeRelevos.lean) propone árboles y
[RellenoLigero](cruces/CodexBRellenoLigero.lean) comprueba que al
unirlos a la ronda 28 y a los múltiplos de tres queda el conjunto
completo de restos. [FaltaUnaClase](cruces/CodexBFaltaUnaClase.lean)
concluye que cada punto requerido está cubierto o en esa clase.

## Cómo se certifica que la excepción es real

Se empieza en la progresión \(a+bn=87377889166+3^{24}n\). Se exploran
todas las rutas inversas de cero a 28 pasos. En cada nodo con
\(3\mid b\) la rama par da \(2a+2bn\) y la impar, disponible cuando
\(a\equiv2\pmod3\), da \((2a-1)/3+(2b/3)n\). Se comprueba que los
pasos conservan la divisibilidad necesaria. Una llegada múltiplo de
tres es imposible a partir de la fecha 16.

El control Python compara cada una de las 6649 progresiones restantes
con las salidas a 16, usando la condición de compatibilidad
\(a\equiv g_r\bmod\gcd(b,3^{2+p_r})\). Hay exactamente dos coincidencias.
En ambas, la división por \(3^{2+p_r}\) da el índice entero para todo n.

En Lean se retiran sólo dos nodos identificados por profundidad, origen
y paso de la progresión. Se proyectan las demás progresiones módulo
\(3^{15}\) usando todos los restos de cada una. El
[filtro](cruces/CodexBFiltroDeLaExcepcion.lean) se comprueba por ambos
lados. En los dos nodos retirados se usa la inyectividad de \(T^{16}\)
en W para identificar los dos viajeros. La
[prueba inversa](cruces/CodexBSoloDosRelevos.lean) fija las fechas
junto con los orígenes, para el mismo n de partida.

## Qué se confía al cálculo

Los generadores durante la elaboración proponen naturales, tablas y
árboles. Se acepta un natural intermedio sólo después de comprobar su
igualdad con la operación anterior. Para los árboles basta verificar
todas las rutas usadas y que no falta ningún resto exigido. Un árbol
defectuoso no convierte un fallo de búsqueda en imposibilidad. Las
comprobaciones de datos se hacen por reducción en el núcleo con
`decide +kernel`. Las pruebas de alcance y de exclusión están separadas.
Las fuentes cortas generan objetos grandes en la carpeta de trabajo local.
Para una reproducción completa se necesita el entorno y la memoria
indicados en [verificación](CodexBPruebas.md).
