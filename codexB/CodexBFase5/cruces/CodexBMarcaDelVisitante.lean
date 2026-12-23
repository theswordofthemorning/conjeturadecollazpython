import CodexBRelojSinCota

/- Codex B · Un testigo de duración mínima no puede volver antes
   a la zona de los pequeños. La distancia al primer regreso identifica
   el punto de encuentro sin necesidad de acotar el viaje completo. -/
namespace CodexBMarcaDelVisitante
open Salidas (iterar sumar)
open CodexBRelojSinCota
open scoped Classical
attribute [local irreducible] Salidas.T iterar
variable {x w y R d e j K q n : ℕ}

def retorno (R y n : ℕ) :=
  0<n ∧ iterar n y<R ∧ ∀ i, 0 < i → i<n → R≤iterar i y

theorem fecha (p : retorno R y d) (h : retorno R y e) : d=e := by
  rcases lt_trichotomy d e with l|l|l
  · exact (p.2.1.not_ge (h.2.2 d p.1 l)).elim
  · exact l
  exact (h.2.1.not_ge (p.2.2 e h.1 l)).elim

def marca (R K x y q : ℕ) :=
  0<x ∧ ∃ j≤K, ¬breve K x j ∧
  ∃ d, iterar j x=iterar d y ∧ retorno R y (d+q)

theorem origen (a : marca R K x y q) (b : marca R K w y q) : x=w := by
  obtain ⟨f,j,h,p,d,u,v⟩ := a
  obtain ⟨g,i,l,r,e,s,t⟩ := b
  have := Nat.add_right_cancel (fecha v t)
  subst e
  exact distingue f g h l p r (u.trans s.symm)

theorem asigna (a : 0<R) (b : R≤x) (h : 0<K) (l : iterar K x<R)
    (f : fallo K x) :
    ∃ y q, 0<y ∧ y<x ∧ R≤iterar K y ∧ q≤K ∧ marca R K x y q := by
  obtain ⟨j,p,u,v⟩ := donde (a.trans_le b) (l.trans_le b) f
  obtain ⟨y,d,c,g,m,e,t⟩ := visitante u v
  have w : ∃ q, iterar (d+q) y<R :=
    ⟨K-j,by rw [sumar,e,←sumar,Nat.add_sub_of_le p];exact l⟩
  let q := Nat.find w
  have hq : q≤K-j := Nat.find_min' w (by rw [sumar,e,←sumar,Nat.add_sub_of_le p];exact l)
  refine ⟨y,q,c,g,b.trans (t K h m.le),by omega,a.trans_le b,j,p,v,
    d,e.symm,by omega,Nat.find_spec w,?_⟩
  intro i hi hi'
  rcases le_or_gt i d with z|z
  · exact b.trans (t i hi z)
  have g' := Nat.find_min w (show i-d<q by omega)
  rwa [Nat.add_sub_of_le z.le,not_lt] at g'

end CodexBMarcaDelVisitante

#print axioms CodexBMarcaDelVisitante.fecha
#print axioms CodexBMarcaDelVisitante.origen
#print axioms CodexBMarcaDelVisitante.asigna
