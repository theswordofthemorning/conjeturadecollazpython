"""Genera el índice de Avocetas leyendo las cabeceras de sus pruebas sobre el atajo."""

import argparse
from pathlib import Path
import re


BASE = Path(__file__).resolve().parents[1]
DESTINO = BASE / "CodexBAvocetasIndice.md"
PARTES = [
    (629, "Paridad", "Paridad y emparejamientos"),
    (643, "Ciclos", "Copias por duplicación"),
    (648, "Paridad", "Reloj necesario y cobertura"),
    (654, "Ciclos", "Tabla de una órbita periódica"),
    (662, "Ciclos", "Detección de las visitas y adelantos"),
    (675, "Bordes", "La ventana final y el reflejo"),
    (682, "Bordes", "Cuántas excepciones son nuevas"),
    (696, "Ciclos", "Primer plazo de cada copia"),
    (700, "Bordes", "Todos los relojes de la pareja geométrica"),
    (718, "Desfases", "Decisión por desfase y fases de aparición"),
    (738, "Conteo", "Conteo por peso y diferencias"),
    (756, "Conteo", "Recorte e inserción de pares"),
    (764, "Cuatro", "Cuatro viajeros y cuatro relojes"),
    (793, "Semillas", "Las tres familias de columnas"),
    (807, "Doce", "Nueve orígenes más y una excepción en cada nivel desde 72"),
    (811, "Doce", "Unicidad del origen y ley de grado cuatro"),
    (815, "Exponente", "El error y las dos pendientes"),
    (821, "Exponente", "Un viajero por exponente"),
    (828, "Exponente", "Condiciones equivalentes a una lista finita"),
    (831, "Bandas", "Retirar una potencia de tres del período"),
    (837, "Bandas", "Ambas paridades en una banda de alturas"),
    (841, "Huecos", "Tramos disjuntos que comparten una llegada"),
    (848, "Huecos", "Crecimiento certificado y tolerancia a fallos"),
    (857, "Huecos", "Ancho uniforme y selección de inicios por peso"),
    (864, "Niveles", "De tres alturas a una traslación"),
    (871, "Niveles", "La excepción que gana un dígito ternario"),
    (876, "Niveles", "Dos alturas bastan para recuperar la anterior"),
    (881, "Niveles", "Cadenas de columnas impares y bloques repetidos"),
    (885, "Niveles", "Dos alturas con encuentros reales"),
    (889, "NivelUnico", "Una altura mediante dos familias de igualdades"),
    (896, "Tritos", "Tres operaciones y el coste de una respuesta minoritaria"),
    (904, "Tritos", "De las columnas impares al número de cambios"),
    (911, "Borde", "El peso de una clase en cada intervalo de duplicación"),
    (917, "Borde", "Acumular el excedente por altura"),
    (920, "Tolerancia", "Cuántas columnas pueden quedar sin reunión"),
    (923, "Parejas", "Dos parejas fijas y el intervalo hasta veinte veces el paso"),
    (928, "Parejas", "Cinco reglas para seguir una diferencia"),
    (933, "Vueltas", "La fracción reducida de cada excepción"),
    (937, "Vueltas", "El regreso y las dos colas periódicas"),
    (942, "Vueltas", "Cuántas posiciones admiten una vuelta formal"),
    (945, "Siete", "Dos filas de prueba que sostienen repeticiones"),
    (949, "Siete", "Las siete leyes de una fila real"),
    (953, "Siete", "Una única flecha por índice"),
    (956, "Siete", "Cuándo se puede romper exactamente una flecha"),
    (961, "ParejasConErrores", "Una altura y parejas fijas con errores"),
    (967, "Distinta", "Seguir la posición cuyo bit difiere de los otros dos"),
    (971, "Distinta", "El recorrido exacto y la lista de las parejas visitadas"),
    (974, "Distinta", "El período mínimo de la cadena sin salidas"),
    (977, "Distinta", "Un resto compatible aunque crezca el denominador"),
    (980, "UnResto", "En qué restos deben aparecer ternas distintas"),
    (983, "UnResto", "Sólo las columnas de un resto elegido"),
    (987, "PrefijoConErrores", "El árbol de la progresión elegida"),
    (991, "PrefijoConErrores", "Un solo prefijo de longitud creciente"),
    (994, "PrefijoConErrores", "Proyectar cada diferencia a la lista elegida"),
    (998, "PrefijoConErrores", "Cuántos fallos admite un prefijo creciente"),
    (1001, "SieteFirmas", "Reordenar paridades sin cambiar la llegada"),
    (1005, "SieteFirmas", "Las siete firmas y la exclusión inversa"),
    (1009, "SieteFirmas", "Las posiciones de los bordes"),
    (1013, "SieteFirmas", "El número exacto de índices sin copia"),
    (1016, "SieteFirmas", "Por qué tampoco hay otra pareja vecina"),
    (1019, "SieteFirmas", "Dos columnas reproducen todos los prefijos"),
    (1021, "Margen", "Seis alturas para eliminar los huecos"),
    (1025, "Margen", "Decisión finita del margen para cualquier largo"),
    (1028, "Margen", "De una cobertura por tramos a un tablero sin huecos"),
    (1030, "RachasMinimas", "El tope para la primera coincidencia entre vecinos"),
    (1034, "RachasMinimas", "Una sola altura decide el primer peso"),
    (1038, "RachasMinimas", "El regreso de las mismas ausencias"),
    (1040, "RachasMinimas", "Saturación de los pesos siguientes"),
    (1043, "RachasMinimas", "Los tres regímenes y la implicación entre tableros"),
    (1045, "UltimoHueco", "La última ausencia de cada código determina el margen óptimo"),
    (1049, "Veintitres", "La dirección de la copia en cada vuelta"),
    (1051, "Veintitres", "Los tres plazos exactos de una racha infinita de ejemplos"),
    (1055, "Tempranas", "Dos visitas por el final de una misma palabra"),
    (1059, "Tempranas", "Los sumandos visibles y la estimación externa"),
    (1064, "Tempranas", "El tope común de peso para los encuentros tempranos"),
    (1066, "Perfiles", "El adelanto y el recorte de los cuatro relojes"),
    (1069, "Perfiles", "Una tabla finita para todas las alturas siguientes"),
    (1072, "Perfiles", "El regreso de todos los perfiles y la prueba de un peso"),
    (1074, "Trece", "Los únicos saltos compatibles en los dos primeros pesos"),
    (1077, "Trece", "Los índices exactos desde la raíz 13"),
    (1079, "Trece", "Dos pasos ganados y el conteo de todas las copias"),
    (1084, "UltimaColumna", "Por qué bastan los relojes posteriores al corte en la última columna"),
    (1088, "UltimaColumna", "Un representante por fase para cualquier plazo adicional fijo"),
    (1092, "UltimaColumna", "Las primeras fases y los cuatro relojes del reparto único"),
    (1096, "RachasDeOchoYNueve", "Las copias conservan el primer plazo relativo"),
    (1099, "RachasDeOchoYNueve", "Rachas de cualquier fase en cada altura suficientemente grande"),
    (1102, "Periodicidad", "Una suma telescópica para el mapa reflejado"),
    (1105, "Periodicidad", "Cuándo sólo cuentan los relojes posteriores al corte"),
    (1110, "Periodicidad", "La tabla finita y el número de errores posibles"),
    (1114, "Periodicidad", "Certificado de infinitud y periodicidad de la respuesta"),
    (1118, "PeriodoComun", "El mismo período para todas las distancias iniciales"),
    (1120, "PeriodoComun", "Un tope menor para el tamaño de la tabla"),
    (1122, "PeriodoComun", "El censo de los mínimos y las 33 vueltas"),
    (1124, "OncePasos", "Los quince valores cíclicos que pueden intervenir hasta once pasos"),
    (1126, "OncePasos", "Las fases que certifican la equivalencia con los tres ciclos"),
    (1129, "OncePasos", "Qué distingue los márgenes siete, ocho, nueve, diez y once"),
    (1132, "DosEscalas", "El intervalo de razones que exige una cita con la rama cero"),
    (1136, "DosEscalas", "Dos escalas incompatibles por un determinante entero"),
    (1139, "DosEscalas", "Huecos de largo exponencial con el margen fijado"),
    (1142, "DosEscalas", "La semilla de llegada máxima y la cota inferior del plazo"),
    (1146, "SeisParejas", "Muchos tramos sin una sola reunión"),
    (1158, "UnaPareja", "Una pareja fija en la misma altura"),
    (1165, "UnaPareja", "Recuperar el doble del intervalo en dieciséis rondas"),
    (1174, "Impares", "Las impares y cuatro excepciones que se repiten"),
    (1182, "Nuevas", "Las firmas nuevas que resisten el corte"),
    (1188, "Nuevas", "Número de preguntas y control ejecutable"),
    (1194, "Estados", "Los estados de las excepciones"),
    (1204, "PlazoEstados", "El coste de los bloques y los mapas a plazo corto"),
    (1211, "Distancias", "La distancia y el número de copias de una firma"),
    (1218, "PerfilesDeCopias", "Un mapa finito de todas las copias a número de pares fijo"),
    (1235, "Datos", "Qué copias resisten con un número fijo de pasos pares"),
    (1250, "Antecesores", "Una familia alterna y se retira en todos los pisos"),
    (1256, "Antecesores", "Dos antecesores y el mismo plazo de llegada a uno"),
    (1260, "Pico", "Un solo antecesor para la rama alta"),
    (1266, "Pico", "Los precios de los restos ternarios y su máximo"),
    (1270, "Pico", "La pregunta que domina y el final de la lista de pesos"),
    (1276, "Ampliacion", "Hasta ocho tercios y sesenta y cinco treintaidosavos"),
    (1285, "Records", "Una cota exponencial inferior para los récords"),
    (1293, "CuatroPisos", "Cuatro pisos para recuperar una pregunta pendiente"),
    (1296, "Firmes", "Rotar palabras de paridad y contar las que no pierden"),
    (1304, "Coste", "El coste de acortar una palabra de máximo excesivo"),
    (1314, "Binomial", "Un mismo coeficiente binomial para las tres listas"),
    (1323, "Entropia", "La tasa exacta del número de firmas"),
    (1332, "ArbolDeRecords", "El árbol de los récords y el menor origen de una llegada"),
    (1342, "FilasDeRecords", "Las filas consecutivas de los récords bastan"),
    (1346, "Reciprocos", "Una cota de 79 para la suma de recíprocos"),
    (1352, "RamasDeCeros", "Una fuga dejaría infinitas ramas que acaban en ceros"),
    (1363, "PrimerIndice", "El menor índice detecta la fuga"),
    (1370, "Rhin", "Una pregunta de ramas bajas por récord con la cota de Rhin"),
    (1378, "Franja", "Cómo calcular los mínimos con una franja de anchura lineal"),
    (1387, "BordeAritmetico", "El mínimo del árbol frente al borde aritmético"),
    (1398, "PeriodoDelSocio", "Una base formal y un período para todos los orígenes por encima del margen"),
    (1410, "DosFracciones", "Cuatro enteros para leer los dos bordes"),
    (1416, "PeriodosComprobados", "La única excepción y su comprobación por intervalos"),
    (1418, "ExcepcionesPermanentes", "Qué excepciones se repiten en todas las copias"),
    (1427, "RecintoFinito", "Una franja encierra la base y permite detectar los ciclos"),
    (1435, "UnaVuelta", "El máximo tiempo de primera repetición basta para las copias"),
    (1442, "PrimerasVisitas", "Cuándo el mapa ya contiene todas las primeras visitas"),
    (1448, "PendienteDelMapa", "La pendiente eventual cuenta las clases de fuga"),
    (1457, "SalidasDelIntervalo", "Las salidas que bastan para comprobar un cierre"),
    (1465, "MayorCierre", "Un techo explícito para el mayor intervalo cerrado"),
    (1470, "PuenteDeCierres", "El mayor cierre global y el origen que lo sigue"),
    (1473, "LosDosPrimeros", "Cómo reconocer el tipo del menor fallo con dos índices"),
    (1484, "GanadoresSinPlazo", "Cuánto sobrevive al quitar el plazo del socio"),
    (1496, "HuecosSinPlazo", "Una subprogresión entera pierde en cada familia"),
    (1501, "NucleoDelLector", "La respuesta exacta requiere memoria sin cota"),
    (1507, "DosLecturas", "Autómatas en las dos direcciones"),
    (1515, "EstadosMedidos", "Estados exigidos por filas y columnas distintas"),
    (1516, "MargenParaTodosLosTiempos", "Una cota de error que sirve para todas las fechas"),
    (1522, "TablaDelPerfil", "Una tabla de residuos para el historial completo"),
    (1528, "LeyDelPerfil", "La ley del historial completo con rival sin plazo"),
    (1533, "DosPlazos", "Dos plazos y una lista finita por origen"),
    (1537, "SubidaSinRivales", "Un rectángulo entero sin rivales durante la subida"),
    (1541, "AjustarAlturas", "Ajustar muchas alturas dentro de una misma bajada"),
    (1550, "ListasSinCota", "Listas finitas que se repiten sin cota"),
    (1562, "PruebaDeRepeticion", "Decidir qué listas se repiten en una progresión"),
    (1575, "LeyDeLasEsquinas", "Ley de la lista completa de encuentros"),
    (1582, "TramosSinFila", "Todos los largos finitos y ninguna progresión entera"),
    (1590, "PendientesDeLosDosRelojes", "Pendientes para cualquier rectángulo de plazos"),
    (1598, "Inicios", "Qué orígenes inician su progresión de copias"),
    (1602, "SaltoDelCuadrado", "Del cuadrado a un intervalo con plazos sin límite"),
    (1608, "DosRelojes36", "Tres cortes de 36 bits para los dos relojes"),
    (1612, "CostePorBloques", "El coste del sumando por bloques de paridades"),
    (1619, "Vuelco", "Qué exigiría una inversión de pendientes"),
    (1623, "CosteExtremo", "Una sola clase alcanza el máximo en cada largo"),
    (1629, "Segundas", "Cuándo vuelve la segunda clase"),
    (1634, "Octavo", "Cuántos restos quedan a menos de un octavo"),
    (1646, "PalomarDeLosPesos", "El precio de evitar una visita repetida"),
    (1655, "IntervalosGrandes", "Comparar potencias de miles de millones de cifras"),
    (1658, "SaltosDelMapa", "Tres bordes y dos escalas de comprobación"),
    (1663, "DosConjuntos", "Dos conjuntos describen cada excepción"),
    (1671, "VentanasConExcepciones", "Ventanas con excepciones y dos plazos de ocho millones"),
    (1680, "Final44", "Los últimos once del mapa de 44 bits"),
    (1684, "CrucesEnLaCola", "Cuándo dos ramas pueden cruzar juntas"),
    (1693, "Pareja44", "Qué se repite en la última pareja de 44 bits"),
    (1696, "Retornos", "Tres plazos para un intervalo de fases"),
    (1709, "RazonDos", "La frontera exacta para dos primeros cruces"),
    (1711, "TechoDelRetorno", "El menor plazo que cubre todas las ventanas"),
    (1715, "OchoYOnce", "Las excepciones que vuelven en ocho u once pasos"),
    (1717, "TechoDeLaPareja", "El plazo mínimo de la pareja"),
    (1719, "VariosCambios", "Varios cambios independientes de la palabra máxima"),
    (1724, "Grado", "El grado exacto de cada franja de pérdida"),
    (1729, "CopiasGuia", "Cuándo vuelve el comienzo entero de la guía"),
    (1735, "OrigenesPequenos", "Cuánto puede durar una excepción con origen pequeño"),
    (1741, "CiclosYDosBits", "Dos bits bastan para acortar una vuelta"),
    (1747, "TechoDeLaFranja", "Un techo explícito para cada franja y tamaño de origen"),
    (1750, "SeisCierres", "Seis últimos largos verificados en el núcleo de Lean"),
    (1760, "CopiarLaFamilia", "La familia entera vuelve a la vez"),
    (1765, "FinalPrescrito", "El mejor comienzo para cualquier final"),
    (1772, "TablasDeFinales", "Una lista finita de todas las tablas de finales"),
    (1783, "MargenDeLosFinales", "Cuántos bits libres necesita un final arbitrariamente largo"),
    (1788, "BloquesDeTablas", "Las tablas también se repiten en bloques"),
    (1793, "DosNovenos", "Todos los desvíos hasta dos novenos"),
    (1801, "SieteTablas", "Siete tablas bastan para todos los largos"),
    (1821, "PlazosDeLasSiete", "El plazo mínimo para ver todos los bloques"),
    (1830, "AcuerdoDeLaFranja", "La pérdida de un prefijo controla el acuerdo de los dos relojes"),
    (1837, "PrimerRival", "Una prueba por cada doce pasos del primer rival"),
    (1843, "BitsDelPrimerRival", "Una cota sublineal por los primeros bits"),
    (1847, "PeriodoCorto", "Reducir el período de los dos relojes"),
    (1855, "HorasActivas", "Un calendario para los dos lados del reloj"),
    (1862, "DestinoSinRival", "Una base para todas las primeras horas"),
    (1867, "PeriodoMinimoComun", "Necesidad de los bits y los tritos del período común"),
    (1874, "TercerBit", "El tercer bit y la fórmula completa"),
    (1882, "RamaInversa", "La rama inversa y los plazos que daría un primer atajo"),
    (1891, "UnSoloAdelanto", "Un adelanto equivale a un atajo"),
    (1897, "CribaDeLaRama", "Dos controles de la rama inversa a 65 536"),
    (1899, "GuiaSinAdelanto", "Los récords y la guía sin adelanto"),
    (1903, "CuatroModuloSeis", "El atajo equivale a una distancia cuatro módulo seis"),
    (1911, "UnaDistancia", "Un problema finito a cada distancia"),
    (1916, "UnaUnidad", "La comparación real mediante los sufijos"),
    (1920, "RelojDelRival", "Un plazo rival para todas las guías"),
    (1926, "FasesPorDistancia", "Dos millones de distancias, 32 000 011 pasos rivales"),
    (1927, "RestarElBloque", "Restar el bloque del retraso"),
    (1930, "DosSentidos", "Una progresión sin reuniones en todo el rectángulo"),
    (1936, "PlazosUniformes", "Una decisión finita para los plazos uniformes con reloj rival fijo"),
    (1944, "LectorEntero", "4 096 distancias y 65 547 pasos en el núcleo"),
    (1952, "UnSoloOrigen", "Un solo origen y el último instante del rival"),
    (1955, "MatrizDeUnReloj", "Una matriz de visitas de un solo largo"),
    (1961, "DistanciaSeis", "La excepción a distancia seis"),
    (1968, "SeisEnLaGuia", "Reuniones efectivas en la guía directa"),
    (1971, "VuelvenJuntas", "Las columnas vuelven juntas con sus primeras fechas"),
    (1977, "DosMinimos", "Dos listas y dos mínimos para 4096 vecinos"),
    (1982, "ExcesoSinDistancia", "Retroceder sin límite de distancia"),
    (1988, "Cumbres", "Dos límites en una misma pareja"),
    (1991, "MismoRival", "La separación está en la órbita del mismo rival"),
    (1997, "AlturaYDuracion", "Altura y duración de la excursión del rival real"),
    (2001, "GirarBloques", "Girar un bloque para poner el máximo al principio"),
    (2009, "MayorSuma", "La mayor suma de toda la franja"),
    (2012, "SumasLargas", "Dos sumas largas y sus fronteras exactas"),
    (2020, "UltimaBajada", "La última bajada del exceso"),
    (2025, "FinalesFinitos", "Una lista finita de finales común a todos los plazos"),
    (2031, "FichaDelRival", "El final de una cita real y su posición"),
    (2036, "RecuentoFinales", "El filtro ternario y el recuento de finales"),
    (2037, "CaminoInverso", "Una apertura del lector construye una reunión real"),
    (2046, "DesdeElCruce", "La misma lista inicia todas las búsquedas"),
    (2049, "CuentaDelLector", "Las 8 777 entradas contadas en el núcleo"),
    (2054, "VisitaDelCruce", "El desplazamiento y el instante dentro del rival"),
    (2060, "PrimerDesacuerdo", "La primera distancia impar determina el comienzo"),
    (2066, "ClaveDelDesacuerdo", "El corte de fase y el caso de distancia nueve"),
    (2068, "OchoEmpates", "Los ocho empates de la fase completa"),
    (2072, "UltimosEmpates", "Cinco fechas posibles para los empates finales"),
    (2080, "DistanciasImpares", "Dos clases impares y el primer tramo certificado"),
    (2082, "CruceDeMetodos", "El cruce de los métodos sobre los mismos orígenes"),
    (2098, "FronteraFinita", "Todos los plazos en los primeros supervivientes"),
    (2106, "RelojesEnCadaPadre", "Una regla en cada progresión y los retrasos necesarios"),
    (2121, "SieteReglas", "Siete esquinas al cambiar el origen"),
    (2122, "LectoresPorPadre", "Errores de un lector con memoria fija"),
    (2123, "PlanosQueVuelven", "Cuándo se repiten las respuestas de un plano entero"),
    (2133, "TresReglasNecesarias", "Tres identidades necesarias en cada padre"),
    (2145, "NumeroDeReglas", "Decidir si bastan n reglas para cubrir una cola"),
    (2152, "CincoReglasNecesarias", "Cinco reglas y dos retrasos que se repiten"),
    (2157, "TodasLasFechas", "Un presupuesto común para todas las fechas"),
]
ULTIMO = 2160
CABECERA = re.compile(r"^/- Codex B · R(\d+) · Avocetas\. ((?:(?!-/|/-)[\s\S])+?) -/$", re.M)


def modulos():
    datos = {}
    for archivo in sorted((BASE / "cruces").glob("CodexBAvocetas*.lean")):
        fuente = archivo.read_text(encoding="utf8")
        cabeceras = CABECERA.findall(fuente)
        if len(cabeceras) != 1:
            raise ValueError(f"Cabecera ausente o repetida en {archivo.name}")
        numero, frase = cabeceras[0]
        numero = int(numero)
        if numero in datos:
            raise ValueError(f"Número repetido R{numero}")
        consultas = len(re.findall(r"^#print axioms\b", fuente, re.M))
        if not consultas:
            raise ValueError(f"Faltan consultas en {archivo.name}")
        datos[numero] = archivo.name, frase.replace("\n", " ").replace("|", r"\|"), consultas
    previstos = set(range(PARTES[0][0], ULTIMO + 1))
    if set(datos) != previstos:
        raise ValueError(f"Revisar el intervalo de módulos {sorted(previstos ^ set(datos))}")
    return datos


def generar():
    datos = modulos()
    total = sum(c for _, _, c in datos.values())
    lineas = [
        "# Avocetas · Registro de resultados de Codex B",
        "",
        "[Entrada y alcance](CodexBAvocetas.md) · [Recibo](evidencia/CodexBCrucesFase5.txt) ·",
        "[Generador](control/CodexBAvocetasIndice.py).",
        "",
        f"R{min(datos)}–{max(datos)}. Hay {len(datos)} módulos Lean y {total} consultas",
        "`#print axioms`. Cada fila reproduce la cabecera de una prueba. Las",
        "hipótesis completas y los enunciados se encuentran en el módulo enlazado.",
        "Las notas explican el razonamiento de cada grupo.",
    ]
    grupos = {n: (archivo, titulo) for n, archivo, titulo in PARTES}
    for numero in sorted(datos):
        archivo, frase, consultas = datos[numero]
        if numero in grupos:
            nota, titulo = grupos[numero]
            lineas.extend([
                "", "## " + titulo, "",
                f"[Ver la explicación](CodexBAvocetas{nota}.md)", "",
                "| Módulo | Resultado | Consultas |", "|---|---|---|",
            ])
        lineas.append(f"| [R{numero}](cruces/{archivo}) | {frase} | {consultas} |")
    return "\n".join(lineas) + "\n"


def principal():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--comprobar", action="store_true", help="compara con el índice guardado")
    if argumentos.parse_args().comprobar:
        if DESTINO.read_bytes() != generar().encode("utf8"):
            raise ValueError(f"Regenerar {DESTINO.name}")
        print("Coincide", DESTINO.name)
    else:
        print(generar(), end="")


if __name__ == "__main__":
    principal()
