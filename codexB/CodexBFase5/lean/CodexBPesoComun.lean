import CodexBDobleMarca

/- Codex B · Se prolongan los J primeros bits hasta la fecha 2J+1.
   Todos los residuos tienen entonces una extensión de peso J+1
   que termina en resto 2 módulo tres. -/
namespace CodexBPesoComun
open Salidas Reinicios CodexBEntradasFijas CodexBPrecioPrefijo CodexBPatronPrefijo
open CodexBPatronCoste CodexBLotePrefijo CodexBDosListas CodexBRecuperaV
open CodexBPiesPerdidos CodexBArbolCima
variable {a A J K b i j w x h d k c m : ℕ} {u v : ℝ} {Q : ℕ → Prop}

def largo (J : ℕ) := J+(J+1)
noncomputable def banda (J : ℕ) : ℝ := 1/(3:ℝ)^(largo J)

theorem iguala (a J K : ℕ) : ∃ A, Copia a J K A ∧
    peso (largo J) A=J+1 ∧ iterar (largo J) A%3=2 := by
  let m := J+1-peso J a
  have p := Cota.tope J a
  have g : 0<m := by unfold m;omega
  obtain ⟨A,f,n⟩ := CodexBPatronPrefijo.elige a J K (by unfold m;omega : m≤J+1)
  obtain ⟨h,r⟩ := final n g
  refine ⟨A,f,?_,r⟩
  obtain ⟨t,rfl⟩ := f
  rw [largo,h,(prefijo _ _ _ _).2 _ le_rfl]
  unfold m
  omega

theorem cabe (g : v≤banda J) (a : ℕ) : Cabe a (largo J) v := by
  intro i t
  apply le_trans g
  rw [banda,coste,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have r := Nat.pow_le_pow_right (show 0<3 by decide) ((Cota.tope i a).trans t)
  exact_mod_cast r.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2^i))

def Ambas (a J K b i w h : ℕ) :=
  Lista a J K b i w h (Conserva b) ∧ Lista a J K b i w h (Falta b)

theorem reduce (e : Lista A (largo J) (K+1) b i w h Q) (q : Copia a J K A) :
    Lista a J K b i w h Q := by
  obtain ⟨U,t,g⟩ := e
  refine ⟨U,t,?_⟩
  intro z u
  obtain ⟨⟨v,r⟩,s⟩ := g _ u
  exact ⟨extiende q (show J≤largo J by unfold largo;omega)
    ⟨3*v,by rw [r,pow_succ];ring⟩,s⟩

theorem prepara (p : 0<a) (o : 0<m) (l : m≤c) (J K : ℕ) :
    ∃ L, ∀ x b j d k h, x%3≠0 → Conserva b x → Llega b j x →
      2*h+2≤k → 4*k+2*h+L≤d → 2^d*x<3^k*(b+1) →
      let C := coste (largo J+c) (J+1+m)
      let r := coste (d+j) (k+peso j x)
      1<r → C*r<banda J → C*r<C*(3/2) →
        Ambas a J K b (largo J+c+(d+j)) (J+1+m+(k+peso j x)) h := by
  obtain ⟨A,v,z,g⟩ := iguala a J K
  have q : 0<A := by obtain ⟨u,h⟩ := v;omega
  obtain ⟨P,r,n⟩ := CodexBPatronPrefijo.elige A (largo J) (K+1) l
  obtain ⟨B,F⟩ := muchos g (by omega : 0<peso (largo J) A+(K+1))
  obtain ⟨D,G⟩ := muchos (final n o).2 (by omega : 0<peso (largo J+c) P+(K+1))
  refine ⟨4*m+B+D,?_⟩
  intro x b j d k h w a' e t f y
  dsimp only
  rw [←z]
  intro u i s
  have p := cabe (le_refl (banda J)) A
  exact ⟨reduce (retenidas q p a' e (F _ (m+k) (c+d) h w (by omega) (by omega)) i) v,
    reduce (perdidas q p r n o e y (G _ _ _ _ w t (by omega)) u i s) v⟩

end CodexBPesoComun

#print axioms CodexBPesoComun.iguala
#print axioms CodexBPesoComun.prepara

