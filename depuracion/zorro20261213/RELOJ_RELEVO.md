# Ratón, Leonas, Cigarras y Vicuñas · El reloj del compañero

17 de diciembre de 2026 · C253, B244 y A243 · [Punto de partida](REVISION_RUTA.md) · [Protocolo](TANDAS.md#una-tanda)

## Pregunta fijada antes del contraste

**C253.** Queremos saber qué compañero adelanta la primera hoja de código menor. Si se pudieran ordenar los lados usando la componente inicial, se podría proponer un testigo sin esperar a que todos salgan. Para cerrar por [inducción](INDUCCION_IMPARES.md) aún haría falta un enlace a un elegido inferior para cada elegido positivo.

**B244.** Conservar juntos el mínimo w, su sumidero, cada lado v y sus dos plazos. Probar como regla de selección la menor fecha de llegada al valor común Z de [las tres fechas](SINCRONIA_HUELLAS.md), con preferencia por w en empates y después por el menor código. Contrastar con la primera hoja menor efectiva. Si aparecen desacuerdos, distinguir la salida, la aportación de Z y la continuación ordinaria. Un lado puede no ser elegido.

**A243.** T en positivos, par a la mitad, impar a (3x+1)/2, incluso tras 1. Fechas desde cero. Para h=13…21, fijar L=2^(h+1), H=⌊6h/5⌋, la red inicial de índices k<L y los mínimos elegidos derechos w en [L,2L). Un voto por mínimo y altura. Guardar primero el resultado de w. Comparar a H+4 y H+5 con la unión de todos los lados iniciales, sin cambiar L ni la componente de partida. El contraste de selección incluye los 418 casos explorados en h=13…18. Reservar h=19…21 para evaluar la regla fuera de esos casos sobre las tablas históricas. Si sólo adelanta el mismo destino, estudiar después qué destinos quedan fuera del criterio.

## C253 · La fecha se puede leer en la componente inicial

Usamos [las listas orientadas](LISTA_TERMINALES.md) con prioridad R, D, P, V. El lado de código 2k es 9k+2 y el de código 2k+1 es 81k+20. S(a) reúne los terminales por bajadas desde a. Sea B la unión de hojas iniciales de la componente y w su mínimo elegido positivo. Ninguna hoja inicial tiene [código distinguido](PRIMER_CODIGO.md) menor que w. Si lo tuviera, el origen de ese código estaría admitido y compartiría la hoja en su fecha cero.

Suponer que hay una salida efectiva de B. El [perfil común](SINCRONIA_HUELLAS.md) da un sumidero s de fuente n con F(s)=36n+27, W=18n+13 y Z=27n+20. Aquí F(a)=3ʳu si a+1=2ʳu con u impar. Alguna hoja de W queda fuera de B. También queda fuera de B alguna de Z, pues Z baja a W por R. Ningún valor cuyas hojas están en B puede ser W ni Z.

**Regla.** Para cada lado v calcular Kᵥ, la primera fecha de T desde su origen hasta Z, mediante el recorrido siguiente. Sumar en enteros con signo.

1. Bajar al primer terminal. Sumar 1 por P, 2 por D, −1 por R y 1 por V.
2. Desde cada terminal t anterior a s, sumar ν₂(t+1)+1 para ir a ⌊F(t)/2⌋ y repetir las bajadas. Son flechas ya activas en la componente.
3. Desde s sumar ν₂(s+1)+2. El resultado es Kᵥ.

Aquí ν₂ denota el exponente de 2. La suma utiliza los caminos de la red inicial. Estos costes comparan fechas físicas y las bajadas siguen siendo gratuitas para determinar una huella. El [camino al sumidero](PROLONGACION_TOTAL.md) es finito. El caso sin salida no necesita elección para esta pregunta.

### Por qué es una primera fecha

En cada paso se transporta la **primera** visita a Z desde el destino hacia el origen. En P se da un paso de T y en D dos. En D no se puede visitar Z en el paso intermedio porque el único predecesor impar de Z es W. R invierte un paso sin pasar por Z. De ahí el signo negativo.

Para V de a=2b+1 a b se tiene F(b)≡3 módulo 4. Al comienzo b no es 2Z, pues P llevaría a Z. Mientras b es impar, T(a)=2T(b)+1. Ninguno de los dos siguientes es Z, pues el predecesor impar tendría que ser W. Tampoco puede ser W ni 2Z, ambos 1 módulo 3, pues la imagen de un impar es 2 módulo 3. Se conserva F(b). Al primer b par se cumple b≡2 módulo 4 y

    2b+1 → 3b+2 → (3b+2)/2 → (3b+2)/4
       b → b/2             → (3b+2)/4.

Antes de confluir, 3b+2 no puede ser Z por la exclusión de W, b/2 por la de 2Z y (3b+2)/2 por ser 1 módulo 3. La diferencia es exactamente un paso. El argumento transporta una visita existente en el extremo inferior sin suponer que la órbita llegue a 1.

Desde t de fuente m, los r=ν₂(t+1) pasos impares consecutivos terminan en 36m+26. El paso siguiente da 18m+13. Durante la racha no se visita Z, porque el primer predecesor no es W y los obtenidos por pasos impares tampoco pueden ser W. El destino es 1 módulo 3. Para el último terminal se llega así a W y un paso después a Z. En las flechas previas los destinos y sus bajadas tienen sus hojas en B. Queda justificada la suma por composición.

[Lean](RelojRelevo.lean) certifica la comparación vertical, la composición con signo por rutas que cumplen las exclusiones y la desigualdad del margen. La traducción del grafo a esas rutas, la racha hasta W, el argumento modular de abajo y la aplicación de los perfiles se justifican por escrito. [Axiomas](evidencia_lean_reloj_relevo.txt).

## B244 · Cuándo sirve el compañero

Para cada v tomar las tres fechas Iᵥ, Jᵥ, Kᵥ del perfil. Se compara siempre con el mismo w. La primera fecha de una hoja de código menor es la primera fila aplicable de esta tabla.

| Condición común a la componente | Fecha desde v |
|---|---|
| Sirve una hoja de W | Iᵥ |
| Falla W y sirve una hoja de Z | Jᵥ |
| Fallan ambos y la primera hoja menor desde Z aparece tras r≥1 pasos | Kᵥ+r |
| No existe esa hoja en toda la continuación y fallan ambos | Ninguna |

En efecto, a partir de B la huella añade S(W), después S(Z) y finalmente el tramo común desde Z. Por lo tanto, para este umbral basta **un lado fijo para todos los plazos**. Se elige el de la menor fecha en la fila que corresponde. Para decidir qué reloj comparar basta inspeccionar W y Z. En la tercera fila se puede ordenar sin conocer r. La existencia de r sigue abierta en general. Para cubrir todas las hojas a la vez pueden hacer falta [dos lados](DOS_REPRESENTANTES.md).

### Un margen suficiente antes de resolver las salidas

Para el tipo u de la salida y sus d reducciones se tiene I=K−(3+u+3d) y J=K−3u. Como ningún lado admite factor 3 y la reducción 16a+3 ↦ 6a+1 da resto 1, las ramas finales 16n+11 y 32n+23 obligan a u=1 cuando n≡1 módulo 3 y a u=0 cuando n≡2. Para n≡0 se permiten los dos tipos pero d=0.

Poner c=24n+17, B₀=c y B₁=2c+1. Si b es el valor en I, una reducción cambia 24a+5 por 9a+2 y multiplica 5b−1 por 3/8. Luego

    (5Bᵤ−1)·8ᵈ = (5b−1)·3ᵈ.

Si d>0, 3 divide 5b−1 por la forma de b. Así d≤D₀=ν₃(10n+7) para u=0 y d≤D₁=ν₃(40n+29) para u=1. Para d=0 las cotas son inmediatas. Los intervalos del descuento respecto de K quedan determinados por n.

| Reloj | n≡0 módulo 3 | Otro resto, u fijo |
|---|---|---|
| I | [3,4] | [3+u,3+u+3Dᵤ] |
| J | [0,3] | [3u,3u] |
| K | [0,0] | [0,0] |

Elegir v de K mínimo. Para un intervalo [a,b], si Kᵥ+b≤Kₓ+a para cada otro lado x, v alcanza el mínimo del reloj pertinente, incluidos empates. Basta comparar Kᵥ−a con Kₓ−b. Cuando falla el margen queda comparar los relojes efectivos. Esta garantía es uniforme en L y H bajo la hipótesis de salida y certifica el orden, incluso si el plazo todavía es insuficiente.

### Dos testigos con los mismos relojes

Para w=18 287, H=15, n=23 459, los orígenes 740 603 y 1 249 769 visitan Z=633 413 en 24 y 20 pasos. Sus salidas son 21 y 17. Sirve W=422 275. El margen protege la elección de 30 859. Desde Z diez pasos llevan a 50 105, de código 11 134, y otros 46 a 1. La [progresión anterior](REVISION_RUTA.md#un-caso-de-los-418) conserva un encuentro. Para t≥1 ya basta el recorrido propio en el corte de su altura.

La elección por K a secas falla al salir de la franja. Entre los [conflictos guardados](relevos_20261216.txt), tomar h=20, L=2 097 152, H=24, s=9 880 107 y w=1 424 583<L. De nuevo sirve W. Se ven las cuatro trayectorias en el [control](evidencia_reloj_relevo.txt).

| Código | I | J | K |
|---|---:|---:|---:|
| 1 424 583 | 36 | 40 | 43 |
| 1 521 271 | 25 | 29 | 32 |
| 3 422 859 | 26 | 27 | 30 |
| 3 605 975 | 31 | 35 | 38 |

Aquí n=617 506, u=1 y D₁=1. El margen exige tres pasos y sólo hay dos. El segundo lado tiene d=1 y el tercero d=0. El segundo encuentra en 25 la hoja 65 127 de código 43 418. El tercero necesita 26. Llegan al mismo Z=16 672 682 en el orden inverso. El destino elegido 195 383 llega a 1 en 70 pasos de T.

## A243 · Cuánto gana la copa

[Resultados](evidencia_reloj_relevo.txt) · [Series](cruce_reloj_relevo_20261217.jsonl) · [Lados individuales](lados_reloj_relevo_20261217.txt.xz)

La condición que cambia es una fecha más de T desde cada origen. Se mantiene el conjunto de lados de la componente inicial. Éxito significa que aparece alguna hoja cuyo código distinguido es inferior a w. La red completa permite además otros contactos. Los dos plazos cuentan éxitos acumulados.

| Mismos 135 111 mínimos derechos | H+4 | H+5 |
|---|---:|---:|
| Sólo el recorrido de w | A = 22 191 | B = 26 768 |
| Todos los lados iniciales | C = 24 501 | D = 29 459 |
| Incremento sobre el recorrido propio | 2310 | 2691 |

La diferencia de incrementos es 381/135111. Entran 496 ganancias y salen 115 porque el mínimo alcanza a su compañero. El primer desacuerdo por h y luego w es 17 275 en h=13. El lado 27 671 da código 2958 en 16 y el propio origen sólo lo logra en 28. En w=21 115 sólo ayuda el código 14 269, menor pero no elegido, que da 7722 en 18.

Para el [tablero de los ángulos](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#el-tablero-de-los-ángulos), F es éxito desde w y C éxito desde algún lado diferente. Aquí I es intersección. Las cinco primeras columnas de datos son numeradores sobre N=135 111. La última ya está dividida.

| Plazo | F | C | I | C−I | Hueco | I−FC |
|---|---:|---:|---:|---:|---:|---:|
| H+4 | 22 191 | 2324 | 14 | 2310 | 110 610 | −16560110/6084994107 |
| H+5 | 26 768 | 2827 | 136 | 2691 | 105 652 | −57298040/18254982321 |

Se separa el contraste de la regla propuesta de la reconstrucción del corte que la inspiró. El margen se dedujo después de examinar los desacuerdos fuera de la franja. Su justificación es aritmética. Las cuentas de margen describen su alcance en las tablas disponibles.

| Alturas | Mínimos | Adicionales en H+5 | Por I | Por J | Por continuación | Basta el margen entre los adicionales |
|---|---:|---:|---:|---:|---:|---:|
| 13…18 | 22 158 | 418 | 382 | 33 | 3 | 407 |
| 19…21 | 112 953 | 2273 | 2070 | 178 | 25 | 2210 |
| Total | 135 111 | 2691 | 2452 | 211 | 28 | 2617 |

De los 418, hay 304 con algún compañero mayor y 228 con alguno mayor y elegido. En el total son 1949 y 1428. **En 742 sólo sirven códigos inferiores sin elegir.** Tener un código bruto inferior no resuelve la obligación de inducción.

La elección por K con los desempates prefijados igualó la primera fecha del grupo hasta H+5 en todos los votos de la franja, incluidos los fracasos censurados. El margen garantiza el orden en 28 099 de las 28 316 componentes con varios lados. En las otras 217 se contrastaron los relojes de la fila aplicable. En 74 de ellas se gana un enlace a H+5. No se deduce una necesidad de 217 excepciones, pues la cota de margen es sólo suficiente.

## Balance y decisión

- **Mismo origen.** Cada fila guarda el lado real, su sumidero y sus tres fechas. El tipo y la profundidad de un lado no se asignan a otro. Para seleccionar un testigo por umbral basta un reloj elegido según W y Z.
- **Distancia al cierre.** El margen garantiza el orden. Sigue haciendo falta un destino menor. Quedan 105 652 votos sin hoja menor a H+5 por esta regla. Entre ellos puede haber descensos de la red por otros mecanismos. No hay cota global sobre la demora posterior a Z.
- **Copa.** Los 2691 enlaces ya cabían en la red completa. El contraste por listas verificó que los 26 699 códigos de destino distintos guardados en los éxitos de todos los lados llegan a 1 en a lo sumo 402 pasos de T en esta población. El criterio de selección vale para cualquier componente con salida. No se ha cerrado ninguna familia infinita adicional ni se ha supuesto independencia entre alturas.

La siguiente pregunta es qué cambia si se acepta una hoja de código grande que ya pertenece a otra componente cuyo mínimo elegido es menor. Se puede aplicar la misma partición en tres fechas a ese predicado fijo sobre hojas. Empezar por los [1780 descensos](REVISION_RUTA.md#comparación-para-elegir-ruta) que quedaron sin explicación en h=13…18, separando la aportación de un lado propio de las entradas desde fuera. Exigir una regla para familias que sigan pendientes al cambiar de altura antes de afinar otro reloj.

## Reproducción

Desde esta carpeta. El [control](control_reloj_relevo.py) parte del [paquete histórico](RELEVO_PORTATIL.md#datos-individuales-sin-repetir-los-censos). Comprueba K contra la primera visita física, I por la reducción de salida y cada éxito contra las bajadas directas. El [contraste](contraste_reloj_relevo.py) usa la lista de flechas y el reloj de pares, verifica que W aporta hojas exteriores y coteja la primera fecha y el destino. Los datos son conteos finitos sobre cortes guardados, sin repetir la construcción de las redes.

En `propio.txt` van h, w, primera fecha relativa y código testigo. En `lados.txt` van h, w, sumidero, lado, I, J, K, etapa, demora posterior a Z, primera fecha relativa, menor código de esa fecha y tres indicadores. Marcan la selección por K, la primera solución hasta H+5 con el mismo desempate y la suficiencia del margen. La fecha relativa cero y el código −1 indican ausencia dentro del plazo. El signo − en etapa indica que W y Z fallan y que la continuación inspeccionada no da solución. Las huellas SHA-256 de ambos textos están en la evidencia.

```sh
set -eu
R=$(mktemp -d)
mkdir "$R/datos"
tar -xJf minimos_20261216.tar.xz -C "$R/datos"
for accion in base medir
do
    python3 -B control_reloj_relevo.py "$accion" --datos "$R/datos" \
        --alturas 13 14 15 16 17 18 19 20 21 --salida "$R"
done
python3 -B contraste_reloj_relevo.py --lados "$R/lados.txt" --tope 1024
cmp "$R/cruce_reloj_relevo_20261217.jsonl" cruce_reloj_relevo_20261217.jsonl
xz -dc lados_reloj_relevo_20261217.txt.xz | cmp - "$R/lados.txt"
cp ../raton20261212/Salidas.lean RelojRelevo.lean "$R/"
(
    cd "$R"
    export LEAN_PATH=. ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2
    lean --version
    lean -j2 -o Salidas.olean Salidas.lean
    lean -j2 RelojRelevo.lean
)
```
