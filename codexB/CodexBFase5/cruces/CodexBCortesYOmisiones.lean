import CodexBPermiso45

/- Codex B · El precio lógico de dejar un arco sin respaldo.
   El punto omitido tendría que estar en un ciclo, y sólo se
   podría omitir un punto de toda su clase identitaria. -/
namespace CodexBCortesYOmisiones
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedPorPrimerCorte (sigue alcanza junto salida primero unica)
open CodexBPermiso45
open CodexBMinimoDeDieciocho (exacta)
open CodexBDosRelevos (cuarenta_y_cinco)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {P : Permiso} {u v x y z i j d : ℕ}

def vuelve (z : ℕ) := ∃ d, 0<d ∧ iterar d z=z
def una (P : Permiso) := ∀ z, bloqueado P z →
  vuelve z ∧ ∀ y, bloqueado P y → Identicos y z → y=z

theorem comun (f : iterar i x=z) : Identicos x z :=
  (CodexBIdentidad.shortcut _ _).mpr ⟨i,0,by rw [iterar,f]⟩

theorem identidad (h : exacta (regla P)) (b : bloqueado P z)
    (q : viajero y) (e : Identicos y z) : salida (paso P) y z := by
  obtain ⟨w,p,f⟩ := representa b.1
  have g := (h _ _ p q).mpr (identicos_trans (comun f) (identicos_symm e))
  exact (CodexBRedPorPrimerCorte.grupo (termina b p f)).mp (conserva g)

theorem solo_una (h : exacta (regla P)) (b : bloqueado P z) (a : bloqueado P y)
    (e : Identicos y z) : y=z := by
  obtain ⟨w,p,f⟩ := representa a.1
  exact unica (termina a p f) (identidad h b p (identicos_trans (comun f) e))

theorem periodico (h : exacta (regla P)) (b : bloqueado P z) : vuelve z := by
  obtain ⟨y,q,i,l,e⟩ := cuarenta_y_cinco (T z) (CodexBUmbralDeVentanas.conserva b.1.1)
  have t : Identicos y z := (CodexBIdentidad.shortcut _ _).mpr
    ⟨i,1,by rw [iterar,iterar,e]⟩
  obtain ⟨⟨j,_,g⟩,_⟩ := identidad h b q t
  have a : 44≤j := b.1.2 y q j g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤j)
  rw [sumar,e] at g
  exact ⟨k+1,by omega,by rw [iterar];exact g⟩

theorem multiplo (f : iterar d z=z) (k : ℕ) : iterar (k*d) z=z := by
  induction k with
  | zero => rw [zero_mul,iterar]
  | succ k ih => rw [Nat.succ_mul,sumar,ih,f]

theorem atrae (v : vuelve z) (e : Identicos y z) : ∃ i, iterar i y=z := by
  obtain ⟨d,l,f⟩ := v
  obtain ⟨i,j,g⟩ := (CodexBIdentidad.shortcut _ _).mp e
  have a : j≤j*d := by simpa using Nat.mul_le_mul_left j l
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le a
  exact ⟨i+k,by rw [sumar,g,←sumar,←t,multiplo f j]⟩

theorem llega (h : una P) (b : bloqueado P z) (e : Identicos y z) :
    alcanza (paso P) y z := by
  obtain ⟨i,f⟩ := atrae (h z b).1 e
  by_cases v : sigue (paso P) y i
  · exact ⟨i,v,f⟩
  obtain ⟨j,_,a,c⟩ := primero v
  exact ⟨j,a,(h z b).2 _ (of_not_not c)
    (identicos_trans (identicos_symm (comun rfl)) e)⟩

theorem caracterizacion : exacta (regla P) ↔ una P := by
  constructor
  · exact fun h _ b=>⟨periodico h b,fun _ a=>solo_una h b a⟩
  intro h x y p q
  refine ⟨CodexBRedConRelevos.misma,?_⟩
  intro e
  apply (por_corte p q).mpr
  by_cases u : ∃ z, bloqueado P z ∧ Identicos x z
  · obtain ⟨z,b,f⟩ := u
    exact ⟨z,llega h b f,llega h b (identicos_trans (identicos_symm e) f)⟩
  obtain ⟨i,j,f⟩ := (CodexBIdentidad.shortcut _ _).mp e
  exact ⟨_,⟨i,fun k _ c=>u ⟨_,c,comun rfl⟩,f⟩,j,
    fun k _ c=>u ⟨_,c,identicos_trans e (comun rfl)⟩,rfl⟩

end CodexBCortesYOmisiones
#print axioms CodexBCortesYOmisiones.solo_una
#print axioms CodexBCortesYOmisiones.periodico
#print axioms CodexBCortesYOmisiones.atrae
#print axioms CodexBCortesYOmisiones.caracterizacion
