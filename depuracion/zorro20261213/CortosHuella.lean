/- Verificación de la cota inferior a plazos cortos. Los coeficientes
   de la tabla se comprueban, sin confiar en su procedimiento de generación. -/
import TablaOrigenes
import OchoHuella
import SieteHuella
namespace CortosHuella
open Salidas RaicesGrafo HuellaPrefijo VecinasPrefijo InversaHuellas

def cubre (t z : Nat) := ∃ r s, buscar r s tabla=true ∧ z=r+s*t

theorem incluir {r s t a : Nat} (p : dentro r s=true) (c : a≤2200*m t) (e : a=r+s*t) :
    cubre t a := by
  simp only [dentro,Bool.or_eq_true,decide_eq_true_eq] at p
  rcases p with h|h
  · have v := Nat.mul_le_mul_right t h.2
    rw [Nat.mul_assoc] at v
    unfold m at c
    omega
  exact ⟨r,s,h,e⟩

theorem cierre (t : Nat) : Cierre (2200*m t) (fun z => z=m t) (cubre t) := by
  constructor
  · intro b a e _ _ h
    have v : b%3=1 ∧ b%2=0 := by change b=m t at e; unfold m at e; omega
    have g : b=a := by unfold Inicio at h; omega
    exact ⟨_,_,inicial,g.symm.trans e⟩
  rintro b a ⟨r,s,f,v⟩ _ l u
  have q := extraer cerrado f
  simp only [vecino,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at q
  obtain ⟨⟨⟨⟨d,p⟩,w⟩,x⟩,y⟩ := q
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero d
  rw [Nat.mul_assoc] at v
  rcases u with g|⟨_,o,g⟩|⟨o,g⟩|⟨g,F,h,e⟩
  · apply incluir p l
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  · apply incluir (w.resolve_left (by omega)) l
    rw [show 4*(24*k)/3=32*k by omega,Nat.mul_assoc]
    omega
  · apply incluir (x.resolve_left (by omega)) l
    rw [show 3*(24*k)/2=36*k by omega,Nat.mul_assoc]
    omega
  have := OchoHuella.filtro h e
  apply incluir (y.resolve_left (by omega)) l
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem minimo {t l a n : Nat} (p : Lado l a) (u : n≤2) (h : Huella (4+n) a (m t)) :
    A n+B n*t≤9*l+2 := by
  obtain ⟨j,v,d⟩ := h
  apply Nat.le_of_not_lt
  intro g
  have x : 3*(9*l+2)≤64*m t := by
    unfold A B at g
    unfold m
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> omega
  have w : iterar j a≤2200*m t := by
    have := VentanasHuella.ampliar (VentanasHuella.techo a j) (by omega : j≤6)
    have z : 3280≤m t := by unfold m; omega
    unfold Lado at p
    omega
  have y : 0<iterar j a := by
    have := RetornoVentanas.permitido p j
    omega
  obtain ⟨r,s,f,q⟩ := contiene (cierre t) y w rfl d
  have c : todo (revisar n) tabla=true := by
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact cero
    · exact uno
    exact dos
  exact (Nat.not_lt_of_le (CincoOrigenes.valida p (extraer c f) v q).2) g

def precio (n t : Nat) := A n+B n*t
theorem exacto {n : Nat} (p : n≤2) (t : Nat) :
    m t%3≠0 ∧ precio n t%9=2 ∧ Huella (4+n) (precio n t) (m t) ∧
      3^(n+1)*(precio n t+16)=16*2^(n+1)*(2*m t+1) := by
  have g : iterar (4+n) (A n)=4373 ∧ TresUnos.peso (4+n) (A n)=n := by
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  have e : precio n t=A n+2^(4+n)*((B n/2^(4+n))*t) := by
    unfold precio B
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> omega
  have d : Baja (iterar (4+n) (precio n t)) (m t) := by
    rw [e,TresUnos.trasladar,g.1,g.2]
    refine Or.inr (Or.inl ?_)
    unfold m B
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> omega
  refine ⟨?_,?_,⟨4+n,by omega,bajar d (base _)⟩,?_⟩
  all_goals
    simp only [precio,m,A,B]
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> omega

theorem sinReloj (t : Nat) : Huella 0 (precio 0 t) (m t) := by
  let a := (4*m t-1)/3
  have d : Baja a (m t) := by
    refine Or.inr (Or.inl ?_)
    unfold a m
    omega
  rw [show precio 0 t=2^4*a by unfold a m precio A B; omega]
  exact SieteHuella.gratis a 4 0 _ (bajar d (base _))

#print axioms cierre
#print axioms minimo
#print axioms exacto
#print axioms sinReloj
end CortosHuella
