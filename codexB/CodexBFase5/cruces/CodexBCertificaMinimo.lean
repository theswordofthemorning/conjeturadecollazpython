import CodexBDosTiemposObligados
import CodexBPeriodoDeRed

/- Codex B · Si se conoce el final de una componente, todas las
   comparaciones pueden hacerse a esa altura. En la primera prueba
   se excluye una salida de 14 leyendo el resto que exigiría. -/
namespace CodexBCertificaMinimo
open CodexBRedDeOmar CodexBExtremosDeRama CodexBRutaAbierta CodexBTextoDeUves
open CodexBArranque CodexBCincoPuertas CodexBNudoCorto CodexBPrevioDeV
open CodexBUltimoBrazo CodexBRegresaPorUves CodexBSufijoDeCinco
open Salidas (iterar T)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {a b x y z n m : ℕ}

def Termina (z : ℕ) := ∀ {w k}, Ruta z w k → k=0

theorem fin_por_resto (p : ¬Padre (((iterar 14 z-1)/3)%589824))
    (g : iterar 16 z%4096∉[3455,1215,2719,1983,1951]) : Termina z := by
  intro y n h
  rcases primera h with u|⟨d,w,k,_,e,_⟩
  · exact u.2
  cases d with
  | una r s =>
    exfalso
    rw [enlace] at e
    apply p
    rw [e.2.2,V,show (3*w+1-1)/3=w by omega,e.2.1.2]
    exact e.2.1.1
  | dos r s =>
    exfalso
    rw [enlace] at e
    obtain ⟨j,f⟩ := e.2.2.1
    apply g
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cinco e.2.1.1).1,puerta]
    split_ifs <;> simp

theorem perfil (p : Termina z) (r : Ruta x z n)
    (q : ∀ y m, Ruta y z m → x≤y) : Minima x := by
  rintro y ⟨w,i,j,h,k⟩
  have t : i≤n := by
    by_contra! l
    have := p (anterior r h l.le)
    omega
  exact q _ _ (une k (anterior h r t))

theorem simple (p : Termina z) (h : Rama x x z n) : Minima x := by
  apply perfil p h.1
  intro y m e
  have := h.2 y m e;omega

theorem base (q : ℕ) (g : ¬previo x) : Rama q x x 0 :=
  ⟨quieta _,fun _ _ p=>Or.inl (vacia p g)⟩

theorem doble (p : Final z) (e : Inicio a) (h : C28 a z) (k : C14 b z)
    (l : a≤x) (g : Rama a x b n) : Minima a := by
  apply perfil (fun r=>termina p r) (ruta28 h)
  intro y m r
  rcases CodexBRutaAbierta.ultima r with u|⟨d,w,i,_,v,c,_⟩
  · have := (sube (ruta28 h)).1;omega
  cases d with
  | una s t =>
    have f := (corta v k).2.2
    subst w
    have := g.2 _ _ c;omega
  | dos s t =>
    have f := (atras v h).2
    subst w
    exact (vacia c (inicial e)).1.ge

theorem descarta (h : C28 a z) (g : Ruta x z n) :
    (x<a → ¬Minima a) ∧ (a<x → ¬Minima x) := by
  have e : Misma x a := ⟨z,_,_,g,ruta28 h⟩
  exact ⟨fun l t=>l.not_ge (t x (simetrica e)),fun l t=>l.not_ge (t a e)⟩

end CodexBCertificaMinimo
#print axioms CodexBCertificaMinimo.fin_por_resto
#print axioms CodexBCertificaMinimo.simple
#print axioms CodexBCertificaMinimo.doble
