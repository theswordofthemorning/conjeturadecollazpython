import CodexBRepartoBinomial

/- Codex B · Si una recta trae m impares de ventaja al empezar,
   para igualar pesos hay que dejar fuera al menos una banda de m
   coeficientes binomiales. Se admite reordenar las parejas sin
   reutilizar la misma casilla del otro lado. -/
namespace CodexBBarreraEmparejar
open Finset Reinicios Salidas CodexBRepartoBinomial
variable {x y a b m d : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

def chicos (d x a h : ℕ) :=
  (range (2^d)).filter fun t=>peso d (x+a*t)<h

theorem numero (d x a h : ℕ) : (chicos d x a h).card=suma d x a (hasta h) := by
  simp [suma,hasta,sum_boole,chicos]

theorem distancia (p : Odd a) (q : Odd b) (d x y l m : ℕ) :
    (chicos d x a (l+m)).card=(chicos d y b l).card+banda d l m := by
  rw [numero,numero,margen p,iguales p q d x y]

theorem barrera (p : Odd a) (q : Odd b) (r : S ⊆ range (2^d))
    (t : ∀ s∈S, f s<2^d) (u : Set.InjOn f ↑S)
    (e : ∀ s∈S, peso d (x+a*s)=peso d (y+b*f s)+m) (l : ℕ) :
    S.card+banda d l m≤2^d := by
  let F := fun s=>peso d (x+a*s)<l+m
  have a1 : (S.filter F).card≤(chicos d y b l).card := by
    apply card_le_card_of_injOn f
    · intro i h
      obtain ⟨v,z⟩ := mem_filter.mp h
      change peso d (x+a*i)<l+m at z
      rw [e i v] at z
      exact mem_filter.mpr ⟨mem_range.mpr (t i v),Nat.add_lt_add_iff_right.mp z⟩
    exact u.mono (show (↑(S.filter F) : Set ℕ) ⊆ ↑S from fun _ h=>(mem_filter.mp h).1)
  have a2 := card_le_card (filter_subset_filter (fun i=>¬F i) r)
  have g := distancia p q d x y l m
  have h := card_filter_add_card_filter_not (s:=range (2^d)) F
  rw [card_range] at h
  change ((range (2^d)).filter F).card=_ at g
  have w := card_filter_add_card_filter_not (s:=S) F
  omega

theorem padre (x s k : ℕ) :
    peso (16+k) (x+589824*s)=peso 16 x+peso k (iterar 16 x+3^(peso 16 x)*9*s) := by
  rw [show 589824*s=2^16*(9*s) by ring,Cota.sumaPeso,(alzar _ _ _).1,(alzar _ _ _).2,
    mul_assoc (3^_)]

theorem padres (r : S ⊆ range (2^d)) (t : ∀ s∈S, f s<2^d) (u : Set.InjOn f ↑S)
    (a : peso 16 y=peso 16 x+m)
    (e : ∀ s∈S, peso (16+d) (x+589824*s)=peso (16+d) (y+589824*f s)) (l : ℕ) :
    S.card+banda d l m≤2^d := by
  have g (i : ℕ) : Odd (3^i*9 : ℕ) :=
    ((by decide : Odd (3:ℕ)).pow).mul (by decide)
  apply barrera (x:=iterar 16 x) (y:=iterar 16 y) (g (peso 16 x)) (g (peso 16 y)) r t u _ l
  intro s h
  have v := e s h
  rw [padre,padre] at v
  omega

end CodexBBarreraEmparejar
#print axioms CodexBBarreraEmparejar.numero
#print axioms CodexBBarreraEmparejar.distancia
#print axioms CodexBBarreraEmparejar.barrera
#print axioms CodexBBarreraEmparejar.padre
#print axioms CodexBBarreraEmparejar.padres
