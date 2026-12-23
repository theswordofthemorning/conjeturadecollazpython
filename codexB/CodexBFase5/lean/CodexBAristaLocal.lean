import CodexBBaseLocal

/- Codex B · Una flecha del árbol grande se lee como función
   de todos los múltiplos positivos. Sirve en las dos direcciones. -/
namespace CodexBAristaLocal
open Filter Salidas CodexBEntorno CodexBArbolCima CodexBCima CodexBCopia
open CodexBRecorrido CodexBProyectar CodexBBajada CodexBFlechaAfin CodexBFila
open CodexBMarcasAltura CodexBPrimerExceso CodexBTechoFisico
variable {b c p H A x y z X Y Z a e d t : ℕ} {f : ℕ → ℕ}

def Copiable (b H A X : ℕ) : Prop :=
  ∀ t, ∃ f, Mueve b H A t f ∧ L (f X)=f (L X)

theorem proyectada (h : Punto b p H A X x a) (g : Punto b p H A (L X) y e)
    (v : Copiable b H A X) : Afin L x y := by
  refine ⟨a,e,h.suave,g.suave,h.enlace g,?_⟩
  rintro (_|t) u
  · omega
  obtain ⟨f,m,w⟩ := v t
  rwa [←h.formula m,←g.formula m]

theorem subida (g : Copia b c f) (q : Zona b y) (r : Sube y z) (l : z≤b) :
    Zona b z ∧ Sube (f y) (f z) := by
  induction r with
  | aqui => exact ⟨q,.aqui _⟩
  | @mas y z o s ih =>
    have v := (crece o).1.trans_le ((CodexBCima.orden s).trans l)
    obtain ⟨w,k⟩ := ih (sigue q v.le) l
    rw [g.paso q v.le] at k
    exact ⟨w,.mas ((g.dos q).trans o) k⟩

theorem dentro (g : Copia b c f) (q : Zona b X) (u : Admite X) (l : cima X≤b) :
    L (f X)=f (L X) := by
  obtain ⟨r,s⟩ := correcta X
  obtain ⟨v,t⟩ := subida g q r l
  have w := fin_unico (correcta _).1 t (correcta _).2 ((g.dos v).trans s)
  obtain ⟨h,m⟩ := Nat.exists_eq_succ_of_ne_zero (pos v).ne'
  rw [m] at l v w
  obtain ⟨j,k⟩ := Nat.exists_eq_succ_of_ne_zero (pos (g.envia v)).ne'
  refine unico_por_altura (retiro ((g.admite q).mpr u) (w.trans k)) ?_
  rw [←m] at l
  exact g.retiro_interior ((unidos u l).mp q) v (by omega) k (retiro u m)

theorem interior (g : Datos b p H A) (q : Zona b X) (u : Admite X)
    (l : cima X≤b) : Zona b (L X) ∧ Copiable b H A X := by
  refine ⟨(unidos u l).mp q,?_⟩
  intro n
  obtain ⟨f,k,m⟩ := copiar g n
  exact ⟨f,m,dentro k q u l⟩

theorem cierre (g : Datos b p H A) (q : Zona b X) (u : X≤b) (l : Baja b d)
    (r : 2^d∣A) (v : Zona b Y) (w : Admite Y) :
    Zona b (L Y) ∧ Copiable b H A Y := by
  have s := cierra l q u
  refine ⟨(CodexBCierreCima.queda s w v).2,?_⟩
  intro n
  obtain ⟨f,k,m⟩ := copiar g n
  have z := CodexBBajada.alzar g.grande g.plazo g.corto l (dvd_mul_of_dvd_left r n) rfl
  have h := cierra z (k.envia q) ((k.interior q).mpr u)
  exact ⟨f,m,k.flecha s h v w⟩

end CodexBAristaLocal

#print axioms CodexBAristaLocal.proyectada
#print axioms CodexBAristaLocal.interior
#print axioms CodexBAristaLocal.cierre
