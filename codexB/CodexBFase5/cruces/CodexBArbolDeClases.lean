import CodexBMinimoDeDieciocho

/- Codex B · Cada hoja cubre toda una progresión antes de la fecha
   44 o identifica un resto pendiente que se verificará a la inversa.
   El certificado se concentra en las dieciocho clases de salida. -/
namespace CodexBArbolDeClases
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBRestriccionDeColor (origen)
open CodexBTestigosDeDieciocho (es)
open CodexBResiduoTrazo (avanza modulo)
open CodexBRutasDeRelevo (tres)
open CodexBTarjetas45 (finales auxiliares fichas antes cubre viaja)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes fichas finales

inductive Arbol
| sale (d w : ℕ)
| falta
| divide (a b c : Arbol)

abbrev Lista := List (ℕ × ℕ)
abbrev Tabla := List (ℕ × ℕ × Arbol)
def entre (z : ℕ) := ∃ w, viajero w ∧ ∃ i≤27, iterar (16+i) w=z
def resto (xs : Lista) (z : ℕ) := ∃ a∈xs, z%3^a.2=a.1
def cubierto (xs : Lista) (z : ℕ) := entre z ∨ resto xs z

def revisa (xs : Lista) (x h : ℕ) : Arbol → Bool
| .falta => xs.contains (x,h)
| .sale d w => es w && decide (d≤27) && iterar (16+d) w==x &&
    decide (2+peso (16+d) w≤h)
| .divide a b c =>
  revisa xs x (h+1) a && revisa xs (x+3^h) (h+1) b &&
    revisa xs (x+2*3^h) (h+1) c

def confirma (xs : Lista) (t : Tabla) :=
  finales.all fun a=> t.any fun u=> u.1==a.g && u.2.1==a.h && revisa xs a.g a.h u.2.2

variable {xs : Lista} {t : Tabla} {u : Arbol} {x h z i w : ℕ}

theorem positivo (p : viajero w) (l : i≤27) (e : iterar (16+i) w=x)
    (v : 2+peso (16+i) w≤h) (g : z%3^h=x) : entre z := by
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le v
  let q := 3^k*(z/3^h)
  let y := w+modulo (16+i) 2*q
  have a : viajero y := by
    rw [viajero,show y=w+589824*(2^i*q) by unfold y modulo;rw [pow_add];ring,
      Nat.add_mul_mod_self_left]
    exact p
  refine ⟨y,a,i,l,?_⟩
  dsimp only [y]
  change iterar (16+i) (w+modulo (16+i) 2*(3^k*(z/3^h)))=z
  rw [(avanza _ _ _ _).1,e,←g,←mul_assoc,←pow_add,←d,Nat.mod_add_div]

theorem desciende (a : revisa xs x h u=true) (b : z%3^h=x) : cubierto xs z := by
  induction u generalizing x h with
  | falta =>
    rw [revisa,List.contains_iff_mem] at a
    exact Or.inr ⟨(x,h),a,b⟩
  | sale i w =>
    simp only [revisa,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
    exact Or.inl (positivo (origen a.1.1.1) a.1.1.2 a.1.2 a.2 b)
  | divide p q r ih jh kh =>
    rw [revisa,Bool.and_eq_true,Bool.and_eq_true] at a
    have l : x<3^h := b ▸ Nat.mod_lt z (by positivity)
    have v : z ≡ x [MOD 3^h] := b.trans (Nat.mod_eq_of_lt l).symm
    rcases tres l v with g|g|g <;> rw [←pow_succ'] at g
    · exact ih a.1.1 (Eq.trans g (Nat.mod_eq_of_lt (by rw [pow_succ'];omega)))
    · exact jh a.1.2 (Eq.trans g (Nat.mod_eq_of_lt (by rw [pow_succ'];omega)))
    exact kh a.2 (Eq.trans g (Nat.mod_eq_of_lt (by rw [pow_succ'];omega)))

theorem completo (c : confirma xs t=true) (l : z%3≠0) : cubierto xs z := by
  rcases CodexBBastanDieciocho.alcanzado l with ⟨w,p,i,a,e⟩|⟨b,p,g⟩
  · exact Or.inl ⟨w,p.1,i,a,e⟩
  have h := p
  rw [fichas,List.mem_append] at h
  rcases h with q|q
  · have f := List.all_eq_true.mp c b q
    obtain ⟨u,_,r⟩ := List.any_eq_true.mp f
    rw [Bool.and_eq_true] at r
    exact desciende r.2 g
  exact Or.inl ⟨_,viaja p _,b.d,by have := antes q;omega,cubre p g⟩

end CodexBArbolDeClases
#print axioms CodexBArbolDeClases.positivo
#print axioms CodexBArbolDeClases.completo
