# Cómo publicar este trabajo

## Alcance del preprint

El borrador presenta el teorema `published_net_solves_maze`. Cubre laberintos cuadrados de lado
`n ≤ 128`, con un inicio y una meta alcanzable, bajo el modelo de aritmética real descrito en el artículo.
Los experimentos de NumPy aportan evidencia adicional sobre la ejecución en float64.

## Qué es "recreable" aquí

- **Lean es el artefacto principal.** Si `lake build` termina sin errores y sin `sorry` (y `#print axioms` solo
  muestra los axiomas estándar), la prueba es correcta en cualquier máquina. Nadie tiene que creerte: lo comprueba
  el verificador.
- **Python reproduce la evidencia numérica** (tablas y figuras del paper) y sirve de prueba diferencial contra los
  pesos reales.
- **LaTeX es la explicación**, no la prueba. El paper cita los nombres exactos de los teoremas en Lean.

## Pasos, en orden

1. **Verificar el artefacto de publicación.** Ejecutar `pwsh scripts/reproduce.ps1` y revisar el PDF.
   El build de Lean comprueba automáticamente la lista de axiomas del teorema principal.
   El proyecto no usa CI (GitHub Actions) para no generar costos: la reproducción se hace en local.
   Antes de etiquetar el release, conviene ejecutarla una vez desde un clon nuevo del repositorio.
2. **Repositorio público en GitHub** con:
   - licencia MIT;
   - `CITATION.cff`;
   - el README con la tabla de estado;
   - un *release* etiquetado (`v1.0`).
3. **DOI en Zenodo:** conectas Zenodo a GitHub y cada release recibe un DOI citable. Es gratis y tarda 10 minutos.
4. **Preprint en arXiv** (categoría principal `cs.LG`, secundarias `cs.LO` y `cs.AI`):
   - La primera vez, arXiv puede pedir un *endorsement*, es decir, que alguien que ya publica en esa categoría te
     avale. Si no conoces a nadie, escribe a autores del área (por ejemplo, TorchLean o LoopedWSP) con el repo ya
     funcionando.
   - Sube el `.tex`, el `.bib` y las figuras, no solo el PDF.
5. **Venue con revisión por pares.** Lo realista para un primer trabajo es un *workshop*: los de ICLR/ICML/NeurIPS
   sobre razonamiento, verificación formal o IA matemática aceptan artículos de 4 a 8 páginas. Revisa las fechas
   del ciclo 2027. Si luego hay más resultados (más redes del catálogo, o la versión RBF-KAN), se puede ampliar a
   conferencia, o a venues de métodos formales como ITP o CPP.
6. **Difusión:**
   - un hilo en X (u otra red) con el link a arXiv y al repo;
   - avisar en Lean Zulip (`#machine learning for theorem proving`);
   - escribir a los autores de LoopedWSP. Es lo más valioso: su trabajo es la base, y son quienes mejor pueden
     evaluar y difundir el tuyo.

## Tono

Etiquetar a los autores originales en X no es pretencioso si el mensaje es concreto y les da crédito, por ejemplo:
"Formalizamos en Lean el transformador de laberintos de LoopedWSP. En aritmética real, su salida marca un
camino más corto en todo laberinto cuadrado de lado hasta 128 con un inicio y una meta alcanzable."
