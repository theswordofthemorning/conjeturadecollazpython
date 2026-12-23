import CodexBReglasHojas

/- Codex B · La regla del mismo reloj admite simultáneamente las
   copias con retraso de todas las hojas de una lista sin V.
   Cada serie contribuye un factor 64/63 a la suma. -/
namespace CodexBComparaHojas
open Salidas Finset CodexBReglaV CodexBColaV CodexBMedidaV CodexBCancelarV
open CodexBEntrada CodexBSincronia CodexBReglasHojas CodexBHojaV
open IgualdadIdentitaria CodexBIdentidad Filter Topology
variable {s : Finset ℕ} {x y i j d n : ℕ}

def apunta (p : ℕ × ℕ) := cadena p.1 p.2
def grupo (s : Finset ℕ) (n : ℕ) := (s ×ˢ range n).image apunta

theorem unico (g : Fija (Activas Cancela) s) (p : x∈s) (q : y∈s)
    (e : iterar d (cadena x i)=iterar d (cadena y j)) : x=y ∧ i=j := by
  have u := CodexBReglasHojas.hojas g p
  have t := CodexBReglasHojas.hojas g q
  have l := (shortcut _ _).mpr ⟨d,d,e⟩
  have f := identicos_trans (identicos_symm (misma u i)) (identicos_trans l (misma t j))
  have h := olvida g
  obtain rfl := separa h p q u t f
  exact ⟨rfl,reloj u (escapa h p u) ⟨d,e⟩⟩

theorem juntas (g : Fija (Activas Cancela) s) (n : ℕ) : Fija (Activas Reloj) (grupo s n) := by
  have f (z : ℕ) (u : z∈grupo s n) : Hoja z ∧ ¬Identicos z 1 := by
    obtain ⟨⟨x,i⟩,t,rfl⟩ := mem_image.mp u
    have p : x∈s := (mem_product.mp t).1
    have l := CodexBReglasHojas.hojas g p
    exact ⟨CodexBHojaV.hojas l i,fun v=>nadie g p (identicos_trans (identicos_symm (misma l i)) v)⟩
  have v (z : ℕ) (h : z∈grupo s n) : 0<z := by
    have t := (f z h).1
    unfold Hoja at t
    omega
  refine ⟨v,fun d=>⟨?_,fun z h=>⟨(f _ h).1,(fuera (v _ h)).mp (f _ h).2 d⟩⟩⟩
  intro x p y q e
  obtain ⟨⟨x,i⟩,a,rfl⟩ := mem_image.mp p
  obtain ⟨⟨y,j⟩,b,rfl⟩ := mem_image.mp q
  obtain ⟨f,l⟩ := unico g (mem_product.mp a).1 (mem_product.mp b).1 (i:=i) (j:=j) e
  change x=y at f
  rw [f,l]

theorem suma (g : Fija (Activas Cancela) s) (n : ℕ) :
    valor peso (grupo s n)=valor peso s*(∑ j∈range n, (1/64:ℝ)^j) := by
  unfold valor grupo
  rw [sum_image,sum_product,sum_mul]
  · refine sum_congr rfl ?_
    intro a _
    rw [mul_sum]
    exact sum_congr rfl (fun i _=>geometrica a i)
  rintro ⟨x,i⟩ a ⟨y,j⟩ b e
  obtain ⟨f,l⟩ := unico g (mem_product.mp a).1 (mem_product.mp b).1
    (i:=i) (j:=j) (d:=0) e
  exact Prod.ext f l

theorem paga (g : Fija (Activas Cancela) s) :
    valor peso s*(64/63)≤CodexBReglasHojas.corta := by
  have l : Tendsto (fun n=>∑ i∈range n, (1/64:ℝ)^i) atTop (𝓝 (64/63)) := by
    simpa only [show (1-(1:ℝ)/64)⁻¹=64/63 by norm_num] using (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/64)
      (by norm_num)).tendsto_sum_nat
  refine le_of_tendsto (l.const_mul (valor peso s)) (Eventually.of_forall ?_)
  intro n
  rw [←suma g n]
  exact debajo (regla debil) carga (juntas g n)

theorem brecha : larga*(64/63)≤CodexBReglasHojas.corta := by
  rw [larga,limite,←le_div_iff₀ (by norm_num : (0:ℝ)<64/63)]
  refine csSup_le ⟨_,∅,⟨by simp,(regla fuerte).vacia⟩,rfl⟩ ?_
  rintro _ ⟨s,p,rfl⟩
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<64/63)).mpr (paga p)

end CodexBComparaHojas

#print axioms CodexBComparaHojas.unico
#print axioms CodexBComparaHojas.juntas
#print axioms CodexBComparaHojas.suma
#print axioms CodexBComparaHojas.brecha

